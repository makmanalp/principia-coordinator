// The checks on one range response, and the way back from a CDN address (worker.js fetchSync/fetchAsync). DOM-free so node
// tests run it.
//   - a range answer is trusted only when it is the bytes asked for: status 206, the body exactly `len` blocks long (shorter
//     only at the end of the file, when Content-Range says so) and, when the server exposes Content-Range, starting at the
//     asked offset. Anything else throws, so nothing wrong reaches the page cache or the saved copy;
//   - a host that redirects to a CDN (Hugging Face) is asked there directly afterwards; any failure there (an expired
//     signature, a wrong body, a network error) is retried once from the address we were given.

/** The body of a range answer for blocks [start, start+len) of `block` bytes, or an Error thrown. `contentRange` is the
 * header's value, or null when the server does not expose it. */
export function rangeBody(status, body, start, len, block, contentRange = null) {
  if (status !== 206) throw new Error(`range request answered ${status} (the server must support Range)`);
  const buf = body instanceof Uint8Array ? body : new Uint8Array(body);
  const want = len * block, from = start * block;
  const m = contentRange ? /^bytes (\d+)-(\d+)\/(\d+|\*)$/.exec(contentRange.trim()) : null;
  if (m && Number(m[1]) !== from) throw new Error(`range answer starts at ${m[1]}, asked ${from}`);
  if (buf.byteLength === want) return buf;
  const total = m && m[3] !== "*" ? Number(m[3]) : null;
  if (total !== null && buf.byteLength > 0 && from + buf.byteLength === total && buf.byteLength < want) return buf; // end of file
  throw new Error(`range answer has ${buf.byteLength} bytes, asked ${want}`);
}

/** get(address) from `at`; when that fails and `at` is not `home`, once more from `home`. */
export function viaHome(at, home, get) {
  try { return get(at); } catch (e) { if (at === home) throw e; return get(home); }
}

/** The same for an async get. */
export async function viaHomeAsync(at, home, get) {
  try { return await get(at); } catch (e) { if (at === home) throw e; return get(home); }
}
