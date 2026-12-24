// SQLite (official sqlite-wasm, vendored) over HTTP range requests: a small read-only VFS with a page cache and
// read-ahead. Runs in a Worker because the VFS reads are synchronous XHR.
// (the bundler-friendly build exports the initialiser as `t`; the package index.mjs renames it)
import { t as sqlite3InitModule } from "./vendor/sqlite-wasm/sqlite3.mjs";
import { idKeys, matchExpr, rangeSql, terms } from "./query.js";

let BLOCK = 4096;              // cache unit: the database page size
const MAX_AHEAD = 64;          // blocks fetched at most by one read-ahead request
const cache = new Map();       // block index -> Uint8Array
const heads = [];              // recent sequential readers: {next, len}
const stats = { requests: 0, bytes: 0 };
let home = "", url = "", size = 0, db = null, classes = [], sqlite3 = null, cardRoot = 0;

function store(start, buf) {
  for (let i = 0; i * BLOCK < buf.length; i++) cache.set(start + i, buf.slice(i * BLOCK, (i + 1) * BLOCK));
  stats.requests++;
  stats.bytes += buf.length;
}

const range = (start, len) => `bytes=${start * BLOCK}-${(start + len) * BLOCK - 1}`;

// A host that answers with a redirect to a CDN (Hugging Face) is asked there directly from then on; when that
// signed address expires, go back to the address we were given.
function fetchSync(start, len) {
  const x = new XMLHttpRequest();
  x.open("GET", url, false);
  x.responseType = "arraybuffer";
  x.setRequestHeader("Range", range(start, len));
  x.send();
  if (x.status !== 206 && url !== home) { url = home; return fetchSync(start, len); }
  if (x.status !== 206) throw new Error(`range request answered ${x.status} (the server must support Range)`);
  url = x.responseURL || url;
  store(start, new Uint8Array(x.response));
}

async function fetchAsync(start, len) {
  const r = await fetch(url, { headers: { Range: range(start, len) } });
  if (r.status !== 206 && url !== home) { url = home; return fetchAsync(start, len); }
  if (r.status !== 206) throw new Error(`range request answered ${r.status} (the server must support Range)`);
  url = r.url || url;
  store(start, new Uint8Array(await r.arrayBuffer()));
}

function block(i) {
  let b = cache.get(i);
  if (b) return b;
  let head = heads.find((h) => i >= h.next && i - h.next <= 2);
  if (head) head.len = Math.min(head.len * 2, MAX_AHEAD);
  else {
    head = { next: 0, len: 1 };
    heads.push(head);
    if (heads.length > 6) heads.shift();
  }
  let len = 1;
  while (len < head.len && !cache.has(i + len) && (i + len) * BLOCK < size) len++;
  head.next = i + len;
  fetchSync(i, len);
  return cache.get(i);
}

function read(dest, offset) {
  let done = 0;
  while (done < dest.length) {
    const at = offset + done;
    if (at >= size) break;
    const b = block(Math.floor(at / BLOCK));
    const from = at % BLOCK;
    const n = Math.min(b.length - from, dest.length - done);
    if (n <= 0) break;
    dest.set(b.subarray(from, from + n), done);
    done += n;
  }
  return done;
}

function installVfs() {
  const { capi, wasm, vfs: vfsApi } = sqlite3;
  const vfs = new capi.sqlite3_vfs();
  const io = new capi.sqlite3_io_methods();
  const fallback = new capi.sqlite3_vfs(capi.sqlite3_vfs_find(null));
  vfs.$iVersion = 2;
  vfs.$szOsFile = capi.sqlite3_file.structInfo.sizeof;
  vfs.$mxPathname = 512;
  vfs.$xRandomness = fallback.$xRandomness;
  vfs.$xSleep = fallback.$xSleep;
  vfs.$xCurrentTime = fallback.$xCurrentTime;
  vfs.$xCurrentTimeInt64 = fallback.$xCurrentTimeInt64;
  io.$iVersion = 1;
  vfsApi.installVfs({
    io: {
      struct: io,
      methods: {
        xClose: () => 0,
        xRead(_f, pDest, n, offset) {
          try {
            const dest = wasm.heap8u().subarray(Number(pDest), Number(pDest) + n);
            const got = read(dest, Number(offset));
            if (got < n) { dest.fill(0, got); return capi.SQLITE_IOERR_SHORT_READ; }
            return 0;
          } catch (e) {
            console.error(e);
            return capi.SQLITE_IOERR_READ;
          }
        },
        xWrite: () => capi.SQLITE_READONLY,
        xTruncate: () => capi.SQLITE_READONLY,
        xSync: () => 0,
        xFileSize(_f, pSize) { wasm.poke(pSize, BigInt(size), "i64"); return 0; },
        xLock: () => 0,
        xUnlock: () => 0,
        xCheckReservedLock(_f, pOut) { wasm.poke(pOut, 0, "i32"); return 0; },
        xFileControl: () => capi.SQLITE_NOTFOUND,
        xSectorSize: () => BLOCK,
        xDeviceCharacteristics: () => capi.SQLITE_IOCAP_IMMUTABLE,
      },
    },
    vfs: {
      struct: vfs,
      name: "httprange",
      methods: {
        xOpen(_v, _name, pFile, flags, pOutFlags) {
          const f = new capi.sqlite3_file(pFile);
          f.$pMethods = io.pointer;
          f.dispose();
          if (pOutFlags) wasm.poke(pOutFlags, flags, "i32");
          return 0;
        },
        xAccess(_v, _n, _f, pOut) { wasm.poke(pOut, 0, "i32"); return 0; },
        xDelete: () => capi.SQLITE_IOERR_DELETE,
        xFullPathname(_v, zName, nOut, zOut) { wasm.cstrncpy(zOut, zName, nOut); return 0; },
      },
    },
  });
}

/** Open `dbUrl`: header first (page size and file size), then the bootstrap's prefetch runs in parallel. */
async function open({ dbUrl, boot }) {
  home = url = dbUrl;
  BLOCK = boot?.page_size || 4096;
  cache.clear();
  heads.length = 0;
  size = BLOCK;
  await fetchAsync(0, 1);
  const h = new DataView(cache.get(0).buffer);
  const pageSize = h.getUint16(16) === 1 ? 65536 : h.getUint16(16);
  size = pageSize * h.getUint32(28);
  if (boot?.bytes && (boot.bytes !== size || pageSize !== BLOCK)) throw new Error("stale-bootstrap");
  if (pageSize !== BLOCK) { BLOCK = pageSize; cache.clear(); }
  await Promise.all((boot?.prefetch ?? []).map(([first, n]) => fetchAsync(first - 1, n)));
  sqlite3 ??= await sqlite3InitModule({ print: () => {}, printErr: (m) => console.warn(m) });
  if (!sqlite3.capi.sqlite3_vfs_find("httprange")) installVfs();
  db?.close();
  db = new sqlite3.oo1.DB("index.sqlite", "r", "httprange");
  db.exec("PRAGMA cache_size=-20000");
  classes = boot?.classes ?? [];
  cardRoot = rows("SELECT rootpage AS p FROM sqlite_schema WHERE name = 'card'")[0].p;
  return { size, pageSize };
}

const rows = (sql, bind) => db.exec({ sql, bind, rowMode: "object", returnValue: "resultRows" });
const CARD = "rid, cls, source, kind, subkind, trust, status, title, who, date, url, flags, pr, snip";
/** The leaf page of the card table holding `rid`, read from its interior pages (all prefetched). */
function cardPage(rid) {
  let page = cardRoot;
  for (let depth = 0; depth < 8; depth++) {
    const b = block(page - 1);
    const at = page === 1 ? 100 : 0;
    if (b[at] !== 5) return page;            // a leaf
    const view = new DataView(b.buffer, b.byteOffset, b.byteLength);
    let next = view.getUint32(at + 8);       // the right-most child
    for (let i = 0, n = view.getUint16(at + 3); i < n; i++) {
      let p = view.getUint16(at + 12 + 2 * i);
      const child = view.getUint32(p);
      p += 4;
      let key = 0;
      for (let k = 0; k < 9; k++) {
        const byte = b[p++];
        key = k === 8 ? key * 256 + byte : key * 128 + (byte & 127);
        if (k < 8 && !(byte & 128)) break;
      }
      if (rid <= key) { next = child; break; }
    }
    page = next;
  }
  return page;
}

/** Fetch the card pages of these records side by side, so showing a page of results costs one round trip, not twenty. */
async function warm(rids) {
  const pages = [...new Set(rids.map(cardPage))].filter((p) => !cache.has(p - 1)).sort((a, b) => a - b);
  const runs = [];
  for (const p of pages) {
    const last = runs.at(-1);
    if (last && p - (last[0] + last[1]) <= 2) last[1] = p - last[0] + 1;
    else runs.push([p, 1]);
  }
  await Promise.all(runs.map(([p, n]) => fetchAsync(p - 1, n)));
}

const cards = (rids) => {
  if (!rids.length) return [];
  const marks = rids.map(() => "?").join(",");
  const byId = new Map(rows(`SELECT ${CARD} FROM card WHERE rid IN (${marks})`, rids).map((r) => [r.rid, r]));
  return rids.map((id) => byId.get(id)).filter(Boolean);
};

async function search({ q, chosen, limit = 20, offset = 0, text = false, any = false }) {
  const exact = [...new Set(offset ? [] : idKeys(q).flatMap((k) =>
    rows("SELECT rid FROM ids WHERE value = ? LIMIT 8", [k]).map((r) => r.rid)))];
  if (exact.length && !text) {            // an identifier that names records: no text search unless asked
    await warm(exact);
    return { exact: cards(exact), hits: [], more: false, relaxed: false, idOnly: true };
  }
  const where = rangeSql(classes, new Set(chosen));
  const run = (op) => rows(
    `SELECT rowid AS rid FROM fts WHERE fts MATCH ? AND ${where} ORDER BY bm25(fts, 8.0, 3.0, 1.0) LIMIT ? OFFSET ?`,
    [matchExpr(q, op), limit, offset]).map((r) => r.rid);
  let rids = terms(q).length ? run(any ? "OR" : "AND") : [], relaxed = false;
  if (!rids.length && !any && !exact.length && terms(q).length > 1) { rids = run("OR"); relaxed = true; }
  const hits = rids.filter((r) => !exact.includes(r));
  await warm([...exact, ...hits]);
  const few = !any && !relaxed && !offset && hits.length < 5 && terms(q).length > 1;
  return { exact: cards(exact), hits: cards(hits), more: rids.length === limit, relaxed, idOnly: false, few };
}

function edgeGroups(table, rid, per = 8) {
  const edges = rows(`SELECT rel, other FROM ${table} WHERE rid = ? LIMIT 400`, [rid]);
  const groups = new Map();
  for (const e of edges) (groups.get(e.rel) ?? groups.set(e.rel, []).get(e.rel)).push(e.other);
  return [...groups].map(([rel, others]) => ({ rel, total: others.length, others: others.slice(0, per) }));
}

async function record({ cid }) {
  const hit = rows("SELECT rid FROM ids WHERE value = ? AND scheme = 'cid'", [cid.toLowerCase()])[0];
  if (!hit) return null;
  const { rid } = hit;
  const detail = rows("SELECT cid, body, authors, ids, tags, extra, external FROM detail WHERE rid = ?", [rid])[0];
  const out = edgeGroups("outl", rid), into = edgeGroups("inl", rid);
  const related = rows("SELECT other FROM related WHERE rid = ? ORDER BY n", [rid]).map((r) => r.other);
  await warm([rid, ...related, ...[...out, ...into].flatMap((g) => g.others)]);
  const fill = (groups) => groups.map(({ rel, total, others }) => ({ rel, total, cards: cards(others) }));
  return { card: cards([rid])[0], detail, out: fill(out), in: fill(into), related: cards(related) };
}

const cidOf = ({ rid }) => rows("SELECT cid FROM detail WHERE rid = ?", [rid])[0]?.cid;

async function recent({ chosen, since, until }) {
  const out = [];
  for (const [i, c] of classes.entries()) {
    // one group per class, so the notes (hundreds a day) never crowd out the week's papers
    if (!chosen.includes(c.key)) continue;
    const rids = rows("SELECT rid FROM card WHERE cls = ? AND date >= ? AND date <= ? ORDER BY date DESC, rid LIMIT 25",
      [i, since, until]).map((r) => r.rid);
    await warm(rids);
    if (rids.length) out.push({ label: c.label, cards: cards(rids) });
  }
  return out;
}

const OPS = { open, search, record, recent, cidOf };
let queue = Promise.resolve();
onmessage = ({ data: { id, op, args } }) => {
  queue = queue.then(async () => {
    const before = { ...stats };
    const t0 = performance.now();
    try {
      const result = await OPS[op](args);
      postMessage({ id, ok: true, result, stats: {
        requests: stats.requests - before.requests, bytes: stats.bytes - before.bytes, ms: performance.now() - t0 } });
    } catch (e) {
      postMessage({ id, ok: false, error: String(e?.message ?? e) });
    }
  });
};
