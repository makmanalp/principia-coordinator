// The index description (bootstrap.json) with a saved copy: a warm visit opens the build it saved at once and checks for a
// newer one in the background, instead of waiting for the network. The DOM-free logic lives here so node tests can run it
// (app.js supplies fetch, localStorage and the worker's open).
//   - the saved copy is only ever used to open that build: the database address is pinned to its version (immutable on
//     Hugging Face) and the page store is keyed by its hash, so an old copy still reads consistent pages;
//   - a description is saved as the known-good copy only after it has opened: one published before its database, or one
//     that can't be read, never replaces a copy that works. A newer one seen in the background is kept beside it as
//     `next`, tried first on the next visit, and dropped if it fails (the known-good copy opens instead);
//   - a saved copy that fails to open is replaced by the network's (the background check's answer when it has one);
//   - a first visit, or storage that refuses, behaves as before: wait for the network.

export const BOOT_KEY = "farmhand-boot:";
const VERSION = 1;
const valid = (b) => Array.isArray(b?.classes) && typeof b.version === "string";

function readRec(storage, url) {
  try {
    const v = JSON.parse(storage?.getItem(BOOT_KEY + url) ?? "null");
    return v?.v === VERSION && valid(v.boot) ? v : null;
  } catch { return null; }
}
function writeRec(storage, url, boot, next) {
  try {
    storage.setItem(BOOT_KEY + url, JSON.stringify(next ? { v: VERSION, boot, next } : { v: VERSION, boot }));
    return true;
  } catch { return false; }
}

/** The saved (known-good) bootstrap for this address, or null (nothing saved, corrupt, another format, storage refused). */
export function readSaved(storage, url) { return readRec(storage, url)?.boot ?? null; }

/** The newer bootstrap seen in the background and not opened yet, or null. */
export function readNext(storage, url) {
  const v = readRec(storage, url);
  return v && valid(v.next) && !sameBuild(v.next, v.boot) ? v.next : null;
}

/** Keep `boot`, which has just opened, as the known-good copy (a pending newer one stays); false when storage refuses. */
export function writeSaved(storage, url, boot) {
  const next = readNext(storage, url);
  return writeRec(storage, url, boot, next && !sameBuild(next, boot) ? next : null);
}

/** Keep `boot` (not opened yet) to try first next time, beside the known-good copy; false with no known-good copy. */
export function writeNext(storage, url, boot) {
  const good = readSaved(storage, url);
  return good ? writeRec(storage, url, good, sameBuild(good, boot) ? null : boot) : false;
}

/** Same published build? (the database's hash when both have it, else version and size) */
/** Days an index build may be old before the page says so: the nightly runs once a day, so three days means it stopped
 * (nobody else is told: no signal leaves the browser). */
export const STALE_DAYS = 3;

/** Whole days since `builtAt` (ISO date or date-time; a date alone counts from midnight UTC) when that is more than
 * `days`, else 0. Unparseable or missing: 0 (the footer already shows what it has). */
export function staleDays(builtAt, now = Date.now(), days = STALE_DAYS) {
  const m = String(builtAt || "").match(/^(\d{4})-(\d{2})-(\d{2})(?:[T ](\d{2}):(\d{2}))?/);
  if (!m) return 0;
  const t = Date.UTC(+m[1], +m[2] - 1, +m[3], +(m[4] || 0), +(m[5] || 0));
  const age = (now - t) / 86400000;
  return age > days ? Math.floor(age) : 0;
}

export const sameBuild = (a, b) => a?.sha256 && b?.sha256 ? a.sha256 === b.sha256 : a?.version === b?.version && a?.bytes === b?.bytes;

/**
 * Get the index open. Returns {first, ready}:
 *   first  resolves {boot, from} as soon as a description is in hand: "saved" at once, else "network" after `fetchBoot()`;
 *   ready  resolves {boot, from, info} when `open(boot)` has opened the database (info is what open returns).
 * Options: storage, url (the saved copy's key), fetchBoot() -> boot, open(boot) -> info,
 *   onNewer(boot) a background check found another build than the one in use, onChecked(state) "same" | "newer" | "failed".
 * Saved copies are tried newest first (`next`, then the known-good one); any failure moves on, then to the network's.
 * A network copy that answers "stale-bootstrap" is fetched once more. Only a copy that opened is saved as known-good.
 */
export function openIndex({ storage, url, fetchBoot, open, onNewer = () => {}, onChecked = () => {} }) {
  let using = null, newer = null, settled = false;
  const failed = [];
  const bad = (b) => failed.some((f) => sameBuild(f, b));
  const good = readSaved(storage, url), pend = readNext(storage, url);
  const queue = [pend, good].filter(Boolean);
  const tell = () => {
    if (newer && settled && !bad(newer) && !sameBuild(newer, using)) { onNewer(newer); newer = null; }
  };
  let check = null;
  const first = queue.length
    ? Promise.resolve({ boot: (using = queue[0]), from: "saved" })
    : fetchBoot().then((boot) => ({ boot: (using = boot), from: "network" }));
  if (queue.length) {
    check = fetchBoot();
    check.then((b) => {
      const same = sameBuild(b, using);
      onChecked(same ? "same" : "newer");
      if (!same && !bad(b)) { newer = b; writeNext(storage, url, b); tell(); } // the next visit tries it first
    }, () => onChecked("failed"));
  }
  const ready = first.then(async (f) => {
    let boot = f.boot, from = f.from, refetched = false;
    const rest = queue.slice(1);
    for (;;) {
      try {
        const info = await open(boot);
        writeSaved(storage, url, boot);
        using = boot;
        settled = true;
        if (from === "saved") tell();
        return boot === f.boot ? { ...f, info } : { boot, from, info, retried: true };
      } catch (e) {
        failed.push(boot);
        if (from === "saved" && pend && sameBuild(boot, pend)) {
          const g = readSaved(storage, url);
          if (g) writeRec(storage, url, g, null); // a pending copy that fails is dropped: the known-good one stays
        }
        let next = null;
        while (rest.length && !next) { const c = rest.shift(); if (!bad(c)) next = c; }
        if (next) { boot = next; using = next; continue; }
        if (from === "network" && (e?.message !== "stale-bootstrap" || refetched)) throw e;
        if (from === "saved") {
          try { next = await (check ?? fetchBoot()); } catch { next = await fetchBoot(); }
          if (bad(next)) throw e; // the same build fails the same way
        } else next = await fetchBoot();
        refetched = true;
        boot = next;
        using = next;
        from = "network";
      }
    }
  });
  return { first, ready };
}

/** null when this page can read the database `boot` describes; else the message to show (the data is newer than the page:
 * a reload fetches the new page; if it persists, the site deploy is behind the data). */
export function schemaSkew(boot, max) {
  const n = Number(boot?.web_schema || 0);
  if (!(n > max)) return null;
  return `This page is older than the data (database layout ${n}; this page reads up to ${max}). Reload the page to get the `
    + "current version. If this message stays, the site is mid-update: try again in a few minutes.";
}
