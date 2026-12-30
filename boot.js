// The index description (bootstrap.json) with a saved copy: a warm visit opens the build it saved at once and checks for a
// newer one in the background, instead of waiting for the network. The DOM-free logic lives here so node tests can run it
// (app.js supplies fetch, localStorage and the worker's open).
//   - the saved copy is only ever used to open that build: the database address is pinned to its version (immutable on
//     Hugging Face) and the page store is keyed by its hash, so an old copy still reads consistent pages;
//   - a saved copy that fails to open is replaced by the network's (the background check's answer when it has one);
//   - a first visit, or storage that refuses, behaves as before: wait for the network.

export const BOOT_KEY = "farmhand-boot:";
const VERSION = 1;

/** The saved bootstrap for this address, or null (nothing saved, corrupt, another format, storage refused). */
export function readSaved(storage, url) {
  try {
    const v = JSON.parse(storage?.getItem(BOOT_KEY + url) ?? "null");
    return v?.v === VERSION && Array.isArray(v.boot?.classes) && typeof v.boot.version === "string" ? v.boot : null;
  } catch { return null; }
}

/** Keep `boot` for the next visit; false when storage refuses (full, private mode). */
export function writeSaved(storage, url, boot) {
  try { storage.setItem(BOOT_KEY + url, JSON.stringify({ v: VERSION, boot })); return true; } catch { return false; }
}

/** Same published build? (the database's hash when both have it, else version and size) */
export const sameBuild = (a, b) => a?.sha256 && b?.sha256 ? a.sha256 === b.sha256 : a?.version === b?.version && a?.bytes === b?.bytes;

/**
 * Get the index open. Returns {first, ready}:
 *   first  resolves {boot, from} as soon as a description is in hand: "saved" at once, else "network" after `fetchBoot()`;
 *   ready  resolves {boot, from, info} when `open(boot)` has opened the database (info is what open returns).
 * Options: storage, url (the saved copy's key), fetchBoot() -> boot, open(boot) -> info,
 *   onNewer(boot) a background check found another build than the one in use, onChecked(state) "same" | "newer" | "failed".
 * A saved copy whose open fails (any error) and a network one that answers "stale-bootstrap" are retried with the network's.
 */
export function openIndex({ storage, url, fetchBoot, open, onNewer = () => {}, onChecked = () => {} }) {
  let using = null, from = "network", check = null, newer = null, settled = false;
  const tell = () => { if (newer && settled && from === "saved") { onNewer(newer); newer = null; } };
  const fresh = () => fetchBoot().then((b) => { writeSaved(storage, url, b); return b; });
  const saved = readSaved(storage, url);
  const first = saved
    ? Promise.resolve({ boot: (using = saved), from: (from = "saved") })
    : fresh().then((boot) => ({ boot: (using = boot), from }));
  if (saved) {
    check = fresh();
    check.then((b) => {
      const same = sameBuild(b, using);
      onChecked(same ? "same" : "newer");
      if (!same) { newer = b; tell(); } // told once the saved build is open: a retry moves to it anyway
    }, () => onChecked("failed"));
  }
  const ready = first.then(async (f) => {
    try {
      const info = await open(f.boot);
      settled = true;
      tell();
      return { ...f, info };
    } catch (e) {
      if (f.from === "network" && e?.message !== "stale-bootstrap") throw e;
      let next;
      try { next = await (check ?? fresh()); } catch { next = await fresh(); }
      if (f.from === "saved" && sameBuild(next, f.boot)) throw e; // the same build fails the same way
      using = next;
      from = "network";
      return { boot: next, from, info: await open(next), retried: true };
    }
  });
  return { first, ready };
}
