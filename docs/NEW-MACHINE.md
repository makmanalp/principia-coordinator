# Moving the nightly to a new machine

Git holds the code. The nightly (`./p chores`) also reads about 850 MB that git does not hold: the notes cache, the lit cache (with the GitHub docs store), the library texts and PDFs, the corpus stores. A machine that starts without them builds a smaller, worse index that still passes most gates. `./p data` moves them, and the doctor refuses to start a night without them.

## On the old machine

```
./p data pack --out DIR              # DIR/principia-data-<date>-<commit>.tar.zst + .manifest.json (for a PUBLIC clone)
./p data pack --out DIR --base private   # smaller, for a machine that clones the private repo
./p data pack --out DIR --split 95M  # numbered .partNNN files + .parts.json (sha256 per part), for a GitHub repo
./p data split PACK --size 95M       # the same for a pack already written
```

Where the pack goes is the owner's call; `pack` itself uploads nothing (`publish` does, below). A temporary private GitHub repo takes the parts as release assets (`gh release create TAG DIR/principia-data-* -R OWNER/REPO`) or as files under 100 MB. A cloud agent's disk takes either form.

What goes in: the input entries of `principia/paths.py` REGISTRY (list `PACK` in `principia/datapack.py`) plus a few gitignored corpus and prior-sweep stores (`EXTRA`). Indexes a build regenerates (`DERIVED`: unified.sqlite, fts, web build) stay out, and so do files the new machine's clone brings. With `--base public` (the default) a tracked file stays out only when the public export checkout (found as `./p pub` finds it) has the same bytes committed; files the export excludes or rewrites are packed, and unpack replaces the untouched public copy without `--force` (don't commit those in the public clone). `work/private/claude-memory/` is packed too. Each entry gets file and byte counts, a record count and a sha256 fingerprint. The git commit is recorded too.

Secrets never go in. `~/.config/principia/secrets.env` is outside the data root. Files named like `*.env`, `*token*` or `*.pem` are skipped. Every packed byte is scanned for the values in secrets.env, and a hit refuses the whole pack, naming only the key. `principia.toml` goes in only when none of its key names looks like a credential. Today its keys are `account.user`, `account.project`, `account.maintainers`, `site.url` and `paths.sessions_dir`, so it goes in. The tool looks only at key names and never prints values.

## Publishing a pack

`./p data publish [--dry-run]` packs (`--base public --split 95M`, in a temp dir) and uploads it as release `data-YYYY-MM-DD[-N]` on the private repo `makmanalp/principia-handover` (`--repo`, `--tag`; `--dir PACKDIR` uploads a pack already written). It uses only `gh api`. It needs your own GitHub login: Claude cloud sessions can read releases but get a 403 on any release write, so publish from the laptop (in cloud chores the `pack` step says it is skipped, with no ALERT). A 403 or 404 elsewhere means no access to the repo. The release stays a draft until every asset's name and size match the local files; on failure the draft is left and the retry and delete commands are printed. Afterwards it keeps the newest release of each of the last 3 days and of the last 4 ISO weeks (`--keep-daily`, `--keep-weekly`) and deletes other `data-YYYY-MM-DD[-N]` releases with their tags; other releases and drafts are never touched. `./p chores` ends with step `pack`, which does this with `--pack` or when the newest data release is over 7 days old; any other failure there is `partial` (ALERT, exit 5).

## On the new machine

1. `git clone` the PUBLIC repo (github.com/makmanalp/principia-coordinator), or the private one if you have access, then `tools/cloud-setup.sh`. It installs rsync if it is missing (`apt-get update && apt-get install -y rsync`, with sudo when not root; the site step and `./p pub` need rsync). It then runs `uv sync`, which installs the Python side including the hf CLI (`.venv/bin/hf`, dependency group `publish`), and checks that the system `python3` is 3.11 or newer (`./p` runs `python3 -I`, not `.venv`). It holds no credentials. On your own machine, also run `tools/install_hooks.sh`.
2. Get the pack: `./p data fetch --from DIR|URL|gh-release:OWNER/REPO@TAG --out DIR`. URL means the address of the `.parts.json`, the `.manifest.json` or the pack itself; the tool fetches the rest. gh-release uses `gh release download`, so a private repo works with your gh login. Then run `./p data unpack DIR`, which takes the parts directory, a `.parts.json` or a whole pack. It checks every part's size and sha256 and refuses on a missing or bad part. It then extracts to a staging folder, checks every file's size and sha256 and each entry's record count against the manifest, and only then moves the files into place. On any mismatch it refuses and moves nothing. It also refuses to overwrite a file that has different content unless you pass `--force`. The manifest becomes `log/data_manifest.json`, the doctor's baseline.
3. Don't create `principia.toml` before unpacking: the pack brings it, and unpack refuses to overwrite one that differs. Then edit `principia.toml` `[paths] sessions_dir` for this machine. If the export checkout is not in a scratchpad, set `PRINCIPIA_EXPORT_DIR` or `[paths] export_dir`. The scratchpad glob still works as a fallback, and `./p pub` and `farmhand deploy` print which source they used.
4. Logins: `gh auth login`, `.venv/bin/hf auth login` (or `HF_TOKEN`), the secrets file at `~/.config/principia/secrets.env` (copy it by hand, never in the pack). `node` must be on PATH for the site tests.
5. Claude's memory (in the pack; a private clone also has it): copy `work/private/claude-memory/memory/` to `~/.claude/projects/<slug>/memory/` (`<slug>` is the checkout path with `/` as `-`), or point the `autoMemoryDirectory` setting at that folder (README there).
6. Run `./p chores --doctor`. It must say `doctor: ok`. On a first build it refuses only for `unified_db` (derived, not packed): run `./p chores --skip publish,site` first, as the message says.
7. Run `./p chores --dry-run`, then the real run (`./p jobs run chores --owner <you> --mem-gb 0 -- ./p chores`).

Linux: the code uses only the standard library (tarfile, hashlib), with no BSD flags. A `.zst` pack needs Python 3.14 or newer, or the `zstd` tool (`uv python install 3.14` gets the first).

## The doctor

`./p chores --doctor` runs alone. It also runs as step 0 of every chores run, and exit 1 stops the run. It refuses when:

- a required input is missing (`index`, `library`, `notes_cache`, `lit_cache`, `config`);
- a guarded input is gone or more than 5% smaller (records, files, or bytes for a single file) than in `log/data_manifest.json` or the last successful cycle (`log/chores/doctor.json`, written when a cycle ends ok or partial);
- a planned step lacks a login or tool: every run needs system `python3` >= 3.11, publish needs `gh` and `hf` logged in (`hf` from `.venv` first), and site needs `gh`, `node`, `rsync` and an export checkout. Only presence is reported, each missing item with its fix. `perl` (for `./p pub`) and `uv` are reported but do not refuse. The doctor also prints which export checkout is in effect and how it was found: `PRINCIPIA_EXPORT_DIR`, `[paths] export_dir`, or the scratchpad glob, which finds nothing on Linux.

`--allow-small ENTRY REASON` accepts an intended shrink. `./p data status` prints the counts the doctor compares.

For the cut-over itself, see work/review/2026-12-31-farmhand-index.md ("How to cut over"): run the new machine beside the old one with uploads off, and compare manifests before switching.
