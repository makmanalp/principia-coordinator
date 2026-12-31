// SQLite (official sqlite-wasm, vendored) over HTTP range requests: a small read-only VFS with a page cache and
// read-ahead. Runs in a Worker because the VFS reads are synchronous XHR.
// (the bundler-friendly build exports the initialiser as `t`; the package index.mjs renames it)
import { t as sqlite3InitModule } from "./vendor/sqlite-wasm/sqlite3.mjs";
import { decodeFacets, idKeys, rangeSql, searchSql as buildSearchSql, sqlString } from "./query.js";
import { countAll, exactRids, needsFacets, rankedRids, suggest } from "./engine.js";
import { PageStore, buildKey, headerMatches, idbBackend, readHeader, sameBlock, storedHeader } from "./pagestore.js";
import { makeGate, shortSql } from "./progress.js";
import { rangeBody, viaHome, viaHomeAsync } from "./net.js";

// The engine (wasm) starts when the worker is created, in parallel with the page's bootstrap and the storage reads,
// not when the database opens. sqlite3.mjs compiles it with WebAssembly.instantiateStreaming (the browser may reuse its compiled code).
const engineAt = performance.now();
let engineMs = null;
const startEngine = () => sqlite3InitModule({ print: () => {}, printErr: (m) => console.warn(m) })
  .then((m) => { engineMs = Math.round(performance.now() - engineAt); return m; });
let engine = startEngine();
engine.catch(() => {}); // marks it handled now; open() awaits it later and restarts the engine on failure

let BLOCK = 4096;              // cache unit: the database page size
const MAX_AHEAD = 64;          // blocks fetched at most by one read-ahead request
const cache = new Map();       // block index -> Uint8Array
const heads = [];              // recent sequential readers: {next, len}
const stats = { requests: 0, bytes: 0 };
let budget = { until: Infinity, hit: false }; // the advanced-mode SQL may read at most SQL_BYTES per run
const SQL_BYTES = 40e6, SQL_ROWS = 200;
let persist = null;            // the PageStore of this build (pagestore.js), or null: pages live only in `cache`
let home = "", url = "", size = 0, db = null, classes = [], sqlite3 = null, ctx = {}, facetPages = [], fx = null;

// Progress for the page (progress.js): what the operation in hand has fetched so far, at most ~8 messages a second. The
// worker's reads are synchronous, but a posted message reaches the page while the worker is busy. The message has no `id`
// (the page matches replies on it), so it can never be taken for a reply.
let cur = null;                // {id, op, r0, b0, stage, restored, fetching, phase, feed, log, saved, mem, ...}
const gate = makeGate();
const origin = new Map();      // block -> how it reached memory: "b" the start-up fetch, "e" a later fetch of this visit, "s" the saved copy
let rec = null;                // only while Analyze runs: {pages: Map(block -> source), now: Set, reqs, reads}; null otherwise, so normal reads pay one test
const saved = new Set();       // blocks restored from the saved copy and not yet read in this visit (the first read counts as "saved")
const LOG_MAX = 25;            // statements and fetches kept in an operation's log (the counts go on)
/** The activity feed (progress.js Feed): events queue here and travel with the next progress message, so a burst of
 * statements is one message. Capped, so a long run can't grow it. */
function feedEv(e) {
  if (!cur) return -1;
  e.n = ++cur.seq;
  if (cur.feed.length < 80) cur.feed.push(e);
  return e.n;
}
const fin = (n, ms) => { if (cur && n > 0 && cur.feed.length < 80) cur.feed.push({ k: "done", n, ms: Math.round(ms * 100) / 100 }); };
function report(force = false) {
  if (!cur || !gate(performance.now(), force)) return;
  const ds = cur.saved - cur.sSaved, dm = cur.mem - cur.sMem;
  if (ds || dm) { cur.sSaved = cur.saved; cur.sMem = cur.mem; cur.feed.push({ k: "cache", saved: ds, mem: dm }); }
  const m = { progress: 1, opId: cur.id, op: cur.op, requests: stats.requests - cur.r0, bytes: stats.bytes - cur.b0, fetching: cur.fetching };
  if (cur.feed.length) m.feed = cur.feed.splice(0);
  if (cur.stage) { m.stage = cur.stage; m.restored = cur.restored; }
  if (cur.phase) { m.total = cur.phase.total; m.done = stats.bytes - cur.phase.base; }
  postMessage(m);
}
const stage = (name) => {
  if (!cur) return;
  endStage();
  cur.stage = name;
  cur.phase = null;
  if (name) { cur.stageN = feedEv({ k: "stage", name }); cur.stageT = performance.now(); }
  report(true);
};
const endStage = () => { if (cur?.stageN) { fin(cur.stageN, performance.now() - cur.stageT); cur.stageN = 0; } };
/** A run of fetches whose total size is known up front (the prefetch list, the pages of a result list). */
const phase = (total) => { if (cur) cur.phase = total > 0 ? { total, base: stats.bytes } : null; };

function store(start, buf) {
  const from = cur?.op === "open" ? "b" : "e";
  for (let i = 0; i * BLOCK < buf.length; i++) {
    cache.set(start + i, buf.slice(i * BLOCK, (i + 1) * BLOCK));
    origin.set(start + i, from);
    rec?.now.add(start + i);
  }
  stats.requests++;
  stats.bytes += buf.length;
  persist?.note(start, buf);
  report();
}

function netDone(n, start, len, t) {
  if (!cur) return;
  const ms = performance.now() - t;
  fin(n, ms);
  rec?.reqs.push([start + 1, start + len, len * BLOCK, ms]);
  cur.log.netN++;
  if (cur.log.net.length < LOG_MAX) cur.log.net.push([start + 1, start + len, ms]);
}

const range = (start, len) => `bytes=${start * BLOCK}-${(start + len) * BLOCK - 1}`;

// A host that answers with a redirect to a CDN (Hugging Face) is asked there directly from then on; when that address
// fails (an expired signature, a wrong body, a network error), it is asked once more from the address we were given.
// Only a body that is exactly the range asked for is stored (net.js rangeBody).
function fetchSync(start, len) {
  if (stats.bytes + len * BLOCK > budget.until) { budget.hit = true; throw new Error("read budget"); }
  if (cur) cur.fetching = true;
  const n = feedEv({ k: "net", p1: start + 1, p2: start + len, bytes: len * BLOCK }), t = performance.now();
  report();
  const got = viaHome(url, home, (at) => {
    const x = new XMLHttpRequest();
    x.open("GET", at, false);
    x.responseType = "arraybuffer";
    x.setRequestHeader("Range", range(start, len));
    x.send();
    const buf = rangeBody(x.status, x.response ?? new ArrayBuffer(0), start, len, BLOCK, x.getResponseHeader("Content-Range"));
    return { buf, at: x.responseURL || at };
  });
  url = got.at;
  netDone(n, start, len, t);
  store(start, got.buf);
}

async function fetchAsync(start, len) {
  if (cur) cur.fetching = true;
  const n = feedEv({ k: "net", p1: start + 1, p2: start + len, bytes: len * BLOCK }), t = performance.now();
  report();
  const got = await viaHomeAsync(url, home, async (at) => {
    const r = await fetch(at, { headers: { Range: range(start, len) } });
    const buf = rangeBody(r.status, r.status === 206 ? await r.arrayBuffer() : new ArrayBuffer(0), start, len, BLOCK, r.headers.get("Content-Range"));
    return { buf, at: r.url || at };
  });
  url = got.at;
  netDone(n, start, len, t);
  store(start, got.buf);
}

function block(i) {
  let b = cache.get(i);
  if (b) {
    if (rec && !rec.pages.has(i)) rec.pages.set(i, rec.now.has(i) ? "n" : origin.get(i) || "e");
    persist?.markUsed(i);
    if (cur) { if (saved.delete(i)) cur.saved++; else cur.mem++; }
    return b;
  }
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
  rec?.pages.set(i, "n");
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

/** The pages stored by earlier visits of this build, once page 0 of the network agrees with the stored one (else they are
 * deleted); null when this browser keeps nothing. `header` is the network's page 0, or null when the stored page 0 itself
 * was the header (the key is the file's hash: nothing to compare with). Never throws. */
async function openStore(boot, loaded, header) {
  try {
    const { store, runs } = await loaded;
    const blocks = new Map();
    for (const r of runs) for (let i = 0; i * BLOCK < r.buf.length; i++) blocks.set(r.start + i, r.buf.subarray(i * BLOCK, (i + 1) * BLOCK));
    if (header && !sameBlock(blocks.get(0), header)) { await store.wipe(); return { store, blocks: new Map() }; }
    return { store, blocks };
  } catch (e) {
    console.warn("page store unavailable", e);
    return null;
  }
}

/** Open `dbUrl`: the header (page size and file size) comes from the saved copy when this build's page 0 is there and the
 * address is `pinned` (a fixed version of the file), else from the network; the bootstrap's prefetch runs next. Pages kept
 * by earlier visits of the same build skip the network. An address that is not pinned (HF `main`, a ?db= address) may
 * already hold a newer build: its page 0 is always fetched and must match the bootstrap (size, page size, build tag) and
 * the stored page 0, else "stale-bootstrap" (nothing of it is stored), so two builds are never mixed. */
async function open({ dbUrl, boot, pinned = false }) {
  const t0 = performance.now(), timing = {};
  const lap = (k) => { timing[k] = Math.round(performance.now() - t0); };
  home = url = dbUrl;
  BLOCK = boot?.page_size || 4096;
  cache.clear();
  origin.clear();
  heads.length = 0;
  persist = null;
  saved.clear();
  size = BLOCK;
  stage("header");
  const key = buildKey(boot);
  const wasm = engine;
  wasm.catch(() => {}); // handled below (await wasm.catch(...)); this only stops an unhandled-rejection warning meanwhile
  const loaded = !key ? null : (async () => {
    const backend = await idbBackend();
    if (!backend) throw new Error("no storage");
    const store = new PageStore(backend, key, BLOCK);
    return { store, runs: await store.load() };
  })();
  loaded?.catch(() => {}); // same: awaited on the next line, where a failure means no saved copy
  const have = loaded ? await loaded.catch(() => null) : null;
  const mine = have && boot?.page_size ? storedHeader(have.runs, BLOCK) : null; // page 0 of this build, from this browser
  const own = pinned ? mine : null;
  if (own) { cache.set(0, own); saved.add(0); origin.set(0, "s"); }
  else await fetchAsync(0, 1);
  timing.headerFrom = own ? "store" : "network";
  lap("header");
  stage("store");
  const head = cache.get(0);
  const { pageSize, bytes } = readHeader(head);
  size = bytes;
  if (!headerMatches(boot, head) || (!own && mine && !sameBlock(mine, head.subarray(0, mine.length)))) {
    persist = null;
    throw new Error("stale-bootstrap"); // another build at this address than the bootstrap (and the store) describe
  }
  if (pageSize !== BLOCK) { BLOCK = pageSize; cache.clear(); origin.clear(); } // no page_size in the bootstrap: the header's
  const kept = loaded && pageSize === boot?.page_size ? await openStore(boot, loaded, own ? null : cache.get(0)) : null;
  lap("store");
  let fromStore = own ? 1 : 0;
  if (kept) {
    for (const [i, b] of kept.blocks) if (!cache.has(i)) { cache.set(i, b); saved.add(i); origin.set(i, "s"); fromStore++; }
    persist = kept.store;
    if (!kept.blocks.size) persist.note(0, cache.get(0)); // a fresh (or just wiped) store starts with the header
  }
  const missing = ([first, n]) => { for (let i = first - 1; i < first - 1 + n; i++) if (!cache.has(i)) return true; return false; };
  const todo = (boot?.prefetch ?? []).filter(missing);
  if (cur) cur.restored = fromStore;
  if (fromStore) { feedEv({ k: "restored", count: fromStore }); report(true); }
  if (todo.length) {
    stage("prefetch");
    phase(todo.reduce((sum, [, n]) => sum + n * BLOCK, 0));
    await Promise.all(todo.map(([first, n]) => fetchAsync(first - 1, n)));
    phase(0);
  }
  lap("prefetch");
  stage("engine");
  sqlite3 = await wasm.catch(() => (engine = startEngine()));
  timing.engineMs = engineMs;
  lap("wasm");
  stage("open");
  if (!sqlite3.capi.sqlite3_vfs_find("httprange")) installVfs();
  db?.close();
  db = new sqlite3.oo1.DB("index.sqlite", "r", "httprange");
  db.exec("PRAGMA cache_size=-20000; PRAGMA query_only=1");
  classes = boot?.classes ?? [];
  ctx = { classes, tiers: boot?.tiers ?? [], schema: Number(boot?.web_schema || 0) };
  facetPages = boot?.facet_pages ?? [];
  fx = null;
  roots = Object.fromEntries(rows("SELECT name, rootpage AS p FROM sqlite_schema WHERE name IN ('card', 'detail')").map((r) => [r.name, r.p]));
  lap("db");
  endStage();
  return { size, pageSize, timing: { ...timing, storedBlocks: fromStore, persistent: Boolean(persist) },
    meta: Object.fromEntries(rows("SELECT k, v FROM meta").map((r) => [r.k, r.v])) };
}

let roots = {};
/** Every statement goes through here (or sql()): one feed line when it starts, its time when it ends, and a short log entry. */
const rows = (sql, bind) => {
  if (!cur) return db.exec({ sql, bind, rowMode: "object", returnValue: "resultRows" });
  const text = shortSql(sql), n = feedEv({ k: "sql", s: text }), t = performance.now();
  report();
  try {
    return db.exec({ sql, bind, rowMode: "object", returnValue: "resultRows" });
  } finally {
    sqlDone(n, text, t, sql, bind);
  }
};
/** The log keeps the full statement and its bound values (bounded) beside the short text, so "Explain" can re-run exactly it. */
const plain = (b) => Array.isArray(b) && b.length <= 100 && b.every((v) => v === null || ["number", "string", "boolean"].includes(typeof v));
function sqlDone(n, text, t, full, bind) {
  if (!cur) return;
  const ms = performance.now() - t;
  fin(n, ms);
  cur.log.sqlN++;
  if (cur.log.sql.length < LOG_MAX) {
    cur.log.sql.push([text, ms, typeof full === "string" && full.length <= 3000 ? full : null, plain(bind) ? bind : null]);
  }
}
const CARD = "rid, cls, source, kind, subkind, trust, status, title, who, date, url, flags, pr, snip";

/** The leaf page of a rowid table holding `rid`, read from its interior pages (card's are prefetched; detail's are read
 * once, then cached). */
function leafPage(root, rid) {
  let page = root;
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

/** Fetch the pages of these records side by side, so showing a page of results costs one round trip, not twenty. */
async function warm(rids, table = "card") {
  const pages = [...new Set(rids.map((r) => leafPage(roots[table], r)))].filter((p) => !cache.has(p - 1)).sort((a, b) => a - b);
  const runs = [];
  for (const p of pages) {
    const last = runs.at(-1);
    if (last && p - (last[0] + last[1]) <= 2) last[1] = p - last[0] + 1;
    else runs.push([p, 1]);
  }
  phase(runs.reduce((sum, [, n]) => sum + n * BLOCK, 0));
  await Promise.all(runs.map(([p, n]) => fetchAsync(p - 1, n)));
  phase(0);
}

const cards = (rids) => {
  if (!rids.length) return [];
  const marks = rids.map(() => "?").join(",");
  const byId = new Map(rows(`SELECT ${CARD} FROM card WHERE rid IN (${marks})`, rids).map((r) => [r.rid, r]));
  return rids.map((id) => byId.get(id)).filter(Boolean);
};

const searchSql = (args) => buildSearchSql(args, ctx);

/** The facet codes of every record (one gzip blob, web_schema 4+): its pages side by side, then decompressed. */
async function facetData() {
  if (fx || ctx.schema < 4) return fx;  // null on an old database: engine.js falls back to SQL filters
  const todo = facetPages.filter(([first]) => !cache.has(first - 1));
  phase(todo.reduce((sum, [, n]) => sum + n * BLOCK, 0));
  await Promise.all(todo.map(([first, n]) => fetchAsync(first - 1, n)));
  phase(0);
  const blob = rows("SELECT data FROM facet WHERE part = 0")[0]?.data;
  if (!blob) return null;
  const raw = new Uint8Array(await new Response(new Blob([blob]).stream().pipeThrough(new DecompressionStream("gzip"))).arrayBuffer());
  fx = decodeFacets(raw);
  return fx;
}

/** What engine.js runs on: this database, the categories and tiers, and the facet codes once loaded. */
const env = { rows: (sql, bind) => rows(sql, bind), ctx: null, fx: null };

async function search({ q, chosen, limit = 20, offset = 0, text = false, any = false, f = null }) {
  env.ctx = ctx;
  const exact = offset ? [] : exactRids(env, q);
  if (exact.length && !text) {            // an identifier that names records: no text search unless asked
    await warm(exact);
    return { exact: cards(exact), hits: [], more: false, relaxed: false, idOnly: true,
      sql: `SELECT rid FROM ids WHERE value IN (${idKeys(q).map(sqlString).join(", ")})` };
  }
  if (needsFacets(env, q, f)) env.fx = await facetData();
  const got = rankedRids(env, { q, chosen, limit, offset, any, f, exact });
  const hits = got.rids.filter((r) => !exact.includes(r));
  await warm([...exact, ...hits]);
  return { exact: cards(exact), hits: cards(hits), more: got.more, relaxed: got.relaxed, idOnly: false,
    few: got.few && hits.length < 5, total: got.total, sql: got.sql, suggest: offset ? [] : suggest(env, q) };
}

/** How many records of every category match, and the facet counts (engine.js countAll). */
async function counts(args) {
  env.ctx = ctx;
  env.fx = await facetData();
  return countAll(env, args);
}

/** The indexed public text of these records (for the highlighted snippet under each hit) and their permalinks. */
async function bodies({ rids }) {
  if (!rids.length) return {};
  await warm(rids, "detail");
  const marks = rids.map(() => "?").join(",");
  const out = Object.fromEntries(rows(`SELECT rid, cid, substr(body, 1, 4000) AS body, ids,
      json_extract(signals, '$.cited_by_count') AS cited FROM detail WHERE rid IN (${marks})`, rids)
    .map((r) => [r.rid, { cid: r.cid, body: r.body, ids: r.ids, cited: r.cited }]));
  // the numbers beside a hit: mentions from other records (notes, parts, memos) and Related rows
  for (const r of rows(`SELECT rid, count(*) AS n FROM inl WHERE rid IN (${marks}) AND rel = 'mentions' GROUP BY rid`, rids)) {
    if (out[r.rid]) out[r.rid].mentions = r.n;
  }
  for (const r of rows(`SELECT rid, count(*) AS n FROM related WHERE rid IN (${marks}) GROUP BY rid`, rids)) {
    if (out[r.rid]) out[r.rid].related = r.n;
  }
  return out;
}

/** The record's links of one direction, grouped by relation; `direct` collects other -> [[dir, rel], ...] on the way. */
function edgeGroups(table, rid, direct, per = 8) {
  const edges = rows(`SELECT rel, other FROM ${table} WHERE rid = ? LIMIT 2000`, [rid]);
  const groups = new Map();
  const dir = table === "inl" ? "in" : "out";
  for (const e of edges) {
    (groups.get(e.rel) ?? groups.set(e.rel, []).get(e.rel)).push(e.other);
    (direct.get(e.other) ?? direct.set(e.other, []).get(e.other)).push([dir, e.rel]);
  }
  return [...groups].map(([rel, others]) => ({ rel, total: others.length, others: others.slice(0, per) }));
}

async function record({ cid }) {
  const hit = rows("SELECT rid FROM ids WHERE value = ? AND scheme = 'cid'", [cid.toLowerCase()])[0];
  if (!hit) return null;
  const { rid } = hit;
  const detail = rows("SELECT * FROM detail WHERE rid = ?", [rid])[0];
  const direct = new Map();
  const out = edgeGroups("outl", rid, direct), into = edgeGroups("inl", rid, direct);
  const related = rows("SELECT other, w, via, ex FROM related WHERE rid = ? ORDER BY n", [rid]);
  await warm([rid, ...related.flatMap((r) => [r.other, r.ex]), ...[...out, ...into].flatMap((g) => g.others)]);
  const fill = (groups) => groups.map(({ rel, total, others }) => ({ rel, total, cards: cards(others) }));
  const byRid = new Map(cards([...new Set(related.flatMap((r) => [r.other, r.ex]))]).map((c) => [c.rid, c]));
  return {
    card: cards([rid])[0], detail, out: fill(out), in: fill(into),
    related: related.filter((r) => byRid.has(r.other)).map((r) => ({ ...byRid.get(r.other), w: r.w, via: r.via, ex: byRid.get(r.ex), direct: direct.get(r.other) || [] })),
  };
}

/** More of one link group of a record. */
async function edges({ rid, dir, rel, offset = 0, limit = 50 }) {
  const table = dir === "in" ? "inl" : "outl";
  const others = rows(`SELECT other FROM ${table} WHERE rid = ? AND rel = ? ORDER BY other LIMIT ? OFFSET ?`,
    [rid, rel, limit, offset]).map((r) => r.other);
  await warm(others);
  return cards(others);
}

/** rid -> cid for these records (the links of a list, upgraded from record/?rid= to record/?id=): their detail pages in one batch. */
async function cids({ rids }) {
  if (!rids.length) return {};
  await warm(rids, "detail");
  return Object.fromEntries(rows(`SELECT rid, cid FROM detail WHERE rid IN (${rids.map(() => "?").join(",")})`, rids).map((r) => [r.rid, r.cid]));
}

const cidOf = ({ rid }) => rows("SELECT cid FROM detail WHERE rid = ?", [rid])[0]?.cid;

/** Newest first across every category: the records with a full date, up to the build day. */
/** `dated` (web_schema 3+): list by adate and, unless `every`, only records the build marked almanac_ok. */
async function almanac({ until, offset = 0, limit = 40, chosen, every = false, dated = false }) {
  const where = chosen?.length ? ` AND ${rangeSql(classes, new Set(chosen), "rid")}` : "";
  const sql = dated
    ? `SELECT rid, adate FROM card WHERE adate <= ?${every ? "" : " AND almanac_ok"}${where} ORDER BY adate DESC, rid LIMIT ? OFFSET ?`
    : `SELECT rid, date AS adate FROM card WHERE length(date) >= 10 AND date <= ?${where} ORDER BY date DESC, rid LIMIT ? OFFSET ?`;
  // the Almanac's default (one category, reviewed records): one index range per category, read newest first and merged here,
  // instead of walking the whole date index past every other category (2.1 MB -> a few pages)
  const perClass = dated && !every && chosen?.length;
  const newest = (cls) => {          // index order (adate DESC); the whole last day too, so ties sort by rid exactly as below
    const got = rows("SELECT rid, adate FROM card WHERE cls = ? AND almanac_ok = 1 AND adate <= ? ORDER BY adate DESC LIMIT ?", [cls, until, offset + limit]);
    const last = got.at(-1)?.adate;
    return last === undefined ? got : [...got.filter((h) => h.adate !== last),
      ...rows("SELECT rid, adate FROM card WHERE cls = ? AND almanac_ok = 1 AND adate = ?", [cls, last])];
  };
  const hits = perClass
    ? classes.flatMap((c, cls) => (chosen.includes(c.key) && c.n > 0 ? newest(cls) : []))
      .sort((a, b) => (a.adate < b.adate ? 1 : a.adate > b.adate ? -1 : a.rid - b.rid)).slice(offset, offset + limit)
    : rows(sql, [until, limit, offset]);
  const adate = new Map(hits.map((h) => [h.rid, h.adate]));
  await warm(hits.map((h) => h.rid));
  return cards(hits.map((h) => h.rid)).map((c) => ({ ...c, adate: adate.get(c.rid) }));
}

/** Advanced mode: any read-only statement, at most SQL_ROWS rows and SQL_BYTES of reading. */
function sql({ sql: text }) {
  const t0 = performance.now();
  budget = { until: stats.bytes + SQL_BYTES, hit: false };
  const shown = shortSql(text), n = feedEv({ k: "sql", s: shown });
  report();
  let stmt = null;
  try {
    stmt = db.prepare(text);
    const columns = stmt.getColumnNames();
    const out = [];
    let truncated = false;
    while (stmt.step()) {
      if (out.length >= SQL_ROWS) { truncated = true; break; }
      out.push(stmt.get([]));
    }
    return { columns, rows: out, truncated, ms: performance.now() - t0 };
  } catch (e) {
    if (budget.hit) throw new Error(`stopped: this query would read more than ${SQL_BYTES / 1e6} MB over the network. Narrow it (a MATCH, a rid range or a LIMIT).`);
    throw e;
  } finally {
    stmt?.finalize();
    budget = { until: Infinity, hit: false };
    sqlDone(n, shown, t0, text, null);
  }
}

/** The tables and their columns, read from the database itself (the SQL view's quick reference never drifts). */
function schema() {
  return rows("SELECT name FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%' AND name NOT LIKE 'fts_%' ORDER BY rowid")
    .map(({ name }) => ({ name, cols: rows(`SELECT name, pk FROM pragma_table_info(${sqlString(name)})`).map((c) => c.name) }));
}

/** The query plan of one logged statement (same text, same bound values). It only reads the schema, which open() has in
 * memory, so it fetches nothing: the reply's `stats.requests` shows it. Not written to the feed or the log. */
function explain({ sql: text, bind }) {
  if (!/^\s*(select|with)\b/i.test(text)) throw new Error("only SELECT statements can be explained");
  const got = db.exec({ sql: `EXPLAIN QUERY PLAN ${text}`, bind: bind?.length ? bind : undefined, rowMode: "object", returnValue: "resultRows" });
  return got.map((r) => ({ id: r.id, parent: r.parent, detail: String(r.detail) }));
}

/** The bytecode of one statement (SQLITE_ENABLE_BYTECODE_VTAB: `bytecode(sql)` compiles it without running it). Read-only,
 * fetches nothing the plan did not; not written to the feed or the log. */
function bytecode({ sql: text }) {
  if (!/^\s*(select|with)\b/i.test(text)) throw new Error("only SELECT statements can be listed");
  return db.exec({ sql: "SELECT addr, opcode, p1, p2, p3, p4, p5, comment FROM bytecode(?) LIMIT 400", bind: [text], rowMode: "array", returnValue: "resultRows" });
}

/** Run one logged statement again, on request only, and measure it: the engine's own counters, the time to compile / first
 * row / last row, and every database page it read with where the page came from (the page recording `rec` is on for this
 * run only). It reads at most SQL_BYTES over the network and counts at most MAX_ROWS rows. Not written to the feed or the log. */
const MAX_ROWS = 10000;
function analyze({ sql: text, bind }) {
  if (!/^\s*(select|with)\b/i.test(text)) throw new Error("only SELECT statements can be analyzed");
  const { capi } = sqlite3;
  const status = (st, name, fallback) => capi.sqlite3_stmt_status(st.pointer, capi[`SQLITE_STMTSTATUS_${name}`] ?? fallback, 0);
  db.exec("PRAGMA shrink_memory"); // SQLite's own page cache would answer a re-run without reading through the VFS: empty it, so every page the statement needs is read (and recorded) again
  rec = { pages: new Map(), now: new Set(), reqs: [] };
  budget = { until: stats.bytes + SQL_BYTES, hit: false };
  const ms = { prepare: 0, first: 0, all: 0 };
  let stmt = null, rows = 0, columns = 0, truncated = false, stopped = null, counters = {};
  const t0 = performance.now();
  try {
    stmt = db.prepare(text);
    ms.prepare = performance.now() - t0;
    columns = stmt.columnCount;
    if (bind?.length) stmt.bind(bind);
    const t1 = performance.now();
    try {
      while (stmt.step()) {
        if (!rows) ms.first = performance.now() - t1;
        if (++rows >= MAX_ROWS) { truncated = true; break; }
      }
    } catch (e) {
      stopped = budget.hit ? `it would read more than ${SQL_BYTES / 1e6} MB over the network` : String(e?.message ?? e);
    }
    ms.all = performance.now() - t1;
    if (!ms.first) ms.first = ms.all;
    counters = { fullscan: status(stmt, "FULLSCAN_STEP", 1), sort: status(stmt, "SORT", 2), autoindex: status(stmt, "AUTOINDEX", 3),
      vmstep: status(stmt, "VM_STEP", 4), reprep: status(stmt, "REPREPARE", 5), run: status(stmt, "RUN", 6),
      filterMiss: status(stmt, "FILTER_MISS", 7), filterHit: status(stmt, "FILTER_HIT", 8), mem: status(stmt, "MEMUSED", 99) };
    const pages = [...rec.pages].map(([b, src]) => [b + 1, src]).sort((a, b) => a[0] - b[0]);
    return { rows, columns, truncated, stopped, ms, counters, pages, reqs: rec.reqs, pageSize: BLOCK,
      scanstatus: typeof capi.sqlite3_stmt_scanstatus_v2 === "function" };
  } finally {
    stmt?.finalize();
    rec = null;
    budget = { until: Infinity, hit: false };
  }
}

const OPS = { open, explain, analyze, bytecode, schema, search, counts, bodies, record, edges, almanac, cidOf, cids, sql, searchSql: (a) => searchSql(a) };
let queue = Promise.resolve();
onmessage = ({ data: { id, op, args } }) => {
  queue = queue.then(async () => {
    const before = { ...stats };
    const t0 = performance.now();
    cur = { id, op, r0: stats.requests, b0: stats.bytes, stage: null, restored: 0, fetching: false, phase: null,
      feed: [], seq: 0, saved: 0, mem: 0, sSaved: 0, sMem: 0, stageN: 0, stageT: 0, log: { sql: [], sqlN: 0, net: [], netN: 0 } };
    try {
      const result = await OPS[op](args);
      postMessage({ id, ok: true, result, stats: {
        requests: stats.requests - before.requests, bytes: stats.bytes - before.bytes, ms: performance.now() - t0,
        // what this operation did, for the page's "stats for nerds" log
        detail: { ...cur.log, saved: cur.saved, mem: cur.mem, kept: persist ? persist.total() : null, memPages: cache.size } } });
      persist?.flush().catch((err) => { console.warn("page store stopped", err); persist = null; });
    } catch (e) {
      postMessage({ id, ok: false, error: String(e?.message ?? e) });
    } finally {
      cur = null;
    }
  });
};
