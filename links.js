// Record links (app.js recLink / doRecord), kept free of the DOM so node tests can run them.

/** The build's short tag carried in record/?rid=<n>&b=<tag>: rids are only valid inside one build of the database. */
export const buildTag = (boot) => String(boot?.sha256 || `b${boot?.bytes}`).slice(0, 10);

/** A click the page may handle itself: plain, primary button. Modified clicks (new tab, new window, download) and middle
 * clicks stay the browser's. */
export const plainClick = (e) => !(e.defaultPrevented || e.metaKey || e.ctrlKey || e.shiftKey || e.altKey || e.button);

/** The cid a record/?rid=&b= address names, or null: another build's tag, no rid, or no such record. `lookup(rid)` -> cid. */
export async function resolveRid({ rid, b }, tag, lookup) {
  if (!rid || b !== tag) return null;
  return (await lookup(rid)) || null;
}
