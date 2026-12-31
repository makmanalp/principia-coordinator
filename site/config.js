// Where the database lives. `?db=<url>` overrides it (local testing: ?db=/out/unified_public.sqlite).
// bootstrap.json is read from the same folder as the database.
export const DB_URL = "https://huggingface.co/datasets/principia-math/collatz-knowledge-graph/resolve/main/unified_public.sqlite";
// How record links are written: "query" = record/?id=<id> (any static host, e.g. GitHub Pages); "path" = record/<id>
// (needs a host rewrite of record/* to record/index.html, e.g. on Cloudflare). Both forms are always read.
export const RECORD_URL_STYLE = "query";
// The newest database layout (bootstrap.json `web_schema`, principia/webindex.py WEB_SCHEMA) this page can read. A newer
// database gets a plain "this page is older than the data, reload" message instead of misread results. Deploy order: the
// site first (raise this with the page code that reads the new layout), the data second; hf_upload refuses a WEB_SCHEMA
// above the live site's value. Keep it equal to WEB_SCHEMA (tests/test_publish_config.py checks).
export const MAX_WEB_SCHEMA = 5;
