// A persistent copy of the database pages this browser has fetched, so a reload or a new tab starts from what earlier
// visits read instead of the network. The worker's page cache (worker.js `cache`) is the working copy: reads by the
// SQLite VFS are synchronous, so persisted pages are loaded into it before the first query (they cannot be fetched
// from storage in the middle of a query). This file is only the bookkeeping:
//   - everything is keyed by the build (bootstrap's sha256), and other builds' entries are deleted when one opens;
//   - the caller checks page 0 against the network's before trusting the rest (worker.js open) and calls wipe() if not;
//   - a size cap: entries are kept by last use, the oldest go first (at open, before loading);
//   - any storage error means "no persistent cache": callers treat a null store as today's in-memory behaviour.
// The backend is a small interface (below), so the logic runs in node tests on a Map; idbBackend is the real one.

export const CAP = 32e6;       // bytes of pages kept per browser
const KEEP = 0.75;             // when over the cap, evict down to this share of it

/** The backend interface: stamps() -> [{key, build, start, len, t}]; runs(build) -> [{start, buf}];
 * write(runs: [{key, build, start, buf}], stamps); remove(keys). Keys are `${build}/${start}`. */
export class PageStore {
  constructor(backend, build, blockSize, cap = CAP, now = Date.now) {
    Object.assign(this, { backend, build, blockSize, cap, now });
    this.stamps = new Map();   // start -> {len, t} of what is stored
    this.owner = new Map();    // block -> start of the stored run holding it (loaded runs only)
    this.fresh = [];           // runs fetched since the last flush: {start, buf}
    this.used = new Set();     // starts of stored runs read since the last flush
    this.chain = Promise.resolve();
  }

  /** Open: drop other builds, evict down to the cap, return the stored runs of this build ([{start, buf}]). */
  async load() {
    const all = await this.backend.stamps();
    const drop = all.filter((s) => s.build !== this.build).map((s) => s.key);
    let mine = all.filter((s) => s.build === this.build);
    let total = mine.reduce((a, s) => a + s.len, 0);
    if (total > this.cap) {
      mine.sort((a, b) => a.t - b.t);
      while (mine.length && total > this.cap * KEEP) { const s = mine.shift(); total -= s.len; drop.push(s.key); }
    }
    if (drop.length) await this.backend.remove(drop);
    const have = new Set(mine.map((s) => s.start));
    const runs = (await this.backend.runs(this.build)).filter((r) => have.has(r.start));
    for (const s of mine) this.stamps.set(s.start, { len: s.len, t: s.t });
    for (const r of runs) for (let i = 0; i * this.blockSize < r.buf.length; i++) this.owner.set(r.start + i, r.start);
    return runs;
  }

  /** A run just fetched from the network (start block, bytes). */
  note(start, buf) { this.fresh.push({ start, buf }); }
  /** A block was read: its stored run counts as used (kept longer). */
  markUsed(block) { const s = this.owner.get(block); if (s !== undefined) this.used.add(s); }

  total() { let n = 0; for (const s of this.stamps.values()) n += s.len; return n; }

  /** Write what is new (within the cap) and refresh the use stamps. Serialised; never throws into the query path. */
  flush() {
    const run = async () => {
      const t = this.now();
      let room = this.cap - this.total();
      const runs = [];
      for (const { start, buf } of this.fresh.splice(0)) {
        if (buf.length > room || (this.stamps.get(start)?.len ?? 0) >= buf.length) continue; // never replace a run by a shorter one
        room -= buf.length;
        runs.push({ key: `${this.build}/${start}`, build: this.build, start, buf });
        for (let i = 0; i * this.blockSize < buf.length; i++) this.owner.set(start + i, start);
      }
      const stamps = runs.map((r) => ({ key: r.key, build: this.build, start: r.start, len: r.buf.length, t }));
      for (const start of this.used.values()) {
        const s = this.stamps.get(start);
        if (s && !stamps.some((x) => x.start === start)) stamps.push({ key: `${this.build}/${start}`, build: this.build, start, len: s.len, t });
      }
      this.used.clear();
      if (!stamps.length) return;
      await this.backend.write(runs, stamps);
      for (const s of stamps) this.stamps.set(s.start, { len: s.len, t: s.t });
    };
    this.chain = this.chain.then(run);
    return this.chain;
  }

  /** The stored pages of this build cannot be trusted: delete them. */
  async wipe() {
    await this.chain.catch(() => {});
    await this.backend.remove([...this.stamps.keys()].map((start) => `${this.build}/${start}`));
    this.stamps.clear();
    this.owner.clear();
    this.used.clear();
  }
}

/** The build key: the bootstrap's sha256 of the database file; bytes for a bootstrap without it. */
export const buildKey = (boot) => (boot?.sha256 ? `sha256-${boot.sha256}` : boot?.bytes ? `bytes-${boot.bytes}-${boot.version || ""}` : null);

/** Page 0 of this build from the stored runs (a copy of `blockSize` bytes), or null when it is missing or not a SQLite header.
 * Safe to use without the network: the store's key is the database's hash. */
export function storedHeader(runs, blockSize) {
  for (const r of runs) {
    if (r.start !== 0 || r.buf.length < blockSize || blockSize < 100) continue;
    const head = r.buf.subarray(0, blockSize);
    if (new TextDecoder("latin1").decode(head.subarray(0, 15)) !== "SQLite format 3") return null;
    return head.slice();
  }
  return null;
}

/** Is the stored page 0 the same bytes as the network's? (Same build, same file: the only reason to trust the rest.) */
export function sameBlock(a, b) {
  if (!a || !b || a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// ---------------------------------------------------------------------- IndexedDB backend
const NAME = "farmhand-pages", V = 1;
const wrap = (req) => new Promise((res, rej) => { req.onsuccess = () => res(req.result); req.onerror = () => rej(req.error); });
const finished = (tx) => new Promise((res, rej) => { tx.oncomplete = () => res(); tx.onerror = tx.onabort = () => rej(tx.error); });

/** IndexedDB, or null where it is missing or refuses (private browsing, blocked storage). */
export async function idbBackend(factory = globalThis.indexedDB) {
  if (!factory) return null;
  let db;
  try {
    const req = factory.open(NAME, V);
    req.onupgradeneeded = () => {
      req.result.createObjectStore("runs", { keyPath: "key" }).createIndex("build", "build");
      req.result.createObjectStore("stamps", { keyPath: "key" });
    };
    db = await wrap(req);
  } catch { return null; }
  return {
    async stamps() { return wrap(db.transaction("stamps").objectStore("stamps").getAll()); },
    async runs(build) {
      const got = await wrap(db.transaction("runs").objectStore("runs").index("build").getAll(build));
      return got.map((r) => ({ start: r.start, buf: r.buf }));
    },
    async write(runs, stamps) {
      const tx = db.transaction(["runs", "stamps"], "readwrite");
      for (const r of runs) tx.objectStore("runs").put(r);
      for (const s of stamps) tx.objectStore("stamps").put(s);
      await finished(tx);
    },
    async remove(keys) {
      const tx = db.transaction(["runs", "stamps"], "readwrite");
      for (const k of keys) { tx.objectStore("runs").delete(k); tx.objectStore("stamps").delete(k); }
      await finished(tx);
    },
  };
}
