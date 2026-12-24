// Where the database lives. `?db=<url>` overrides it (local testing: ?db=/out/unified_public.sqlite).
// bootstrap.json is read from the same folder as the database.
export const DB_URL = "https://huggingface.co/datasets/principia-math/collatz-knowledge-graph/resolve/main/unified_public.sqlite";
// How record links are written: "query" = record/?id=<id> (any static host, e.g. GitHub Pages); "path" = record/<id>
// (needs a host rewrite of record/* to record/index.html, e.g. on Cloudflare). Both forms are always read.
export const RECORD_URL_STYLE = "query";
