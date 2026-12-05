# Keep or Delete with PhotoStructure

Pick photos. Ask PhotoStructure. Keep or delete.

Windows GUI against a **local** [PhotoStructure for Node](https://photostructure.com/server/photostructure-for-node/) library, with an optional **remote** library (SSH + Docker). It opens files and folders in Explorer and sends deletes to the Recycle Bin, so it is Windows-only.

This project was vibe-coded. Fork it, sell it, rewrite it, or ignore it.

License: [MIT](LICENSE). Commercial use, private forks, and closed-source products that include this code are allowed. Keep the copyright notice.

This is not an official PhotoStructure project.

## What it does

- Add folders or files, then **Ask PhotoStructure**.
- PhotoStructure `info` hashes each file; `list --dump --where` finds library rows with the same hashes.
- **Match rotated** (default) uses canonical `pHash0` / `rHash0` / `wHash0` (or upright plain hashes). **Match unrotated only** uses non-zero plain hashes.
- Optional library sync before asking, progress while scanning and matching, retry of error rows.
- Start, stop, update, and open the local PhotoStructure web server (localhost).
- Optional remote server: check, open, and match against that library too.
- Optional image preview (Pillow). Double-click a file or folder cell to open it or show it in Explorer.
- Send **non-PhotoStructure files** (the ones you asked about) to the Recycle Bin when a library already has a copy. Library copies stay. Files whose only remaining copy is also in the same delete are kept, so two evaluated duplicates cannot recycle each other.

It does not write the PhotoStructure library database or edit PhotoStructure settings.

**Raw output** is per file: this file's hashes, WHERE clause, list rows that match those hashes, and same-name library files whose hashes differ. It does not dump the rest of the Ask batch as if it belonged to that file.

## Privacy

- Reads `%APPDATA%\PhotoStructure\settings.toml` for `httpPort` and `libraryDir`.
- Talks to `http://127.0.0.1:<port>/` for the local server.
- Optional remote: SSH to the host you set, then `docker exec` PhotoStructure `list`.
- Optional sign-in creates an ed25519 key under `%APPDATA%\KeepOrDeleteWithPhotoStructure\` and, with your password once, appends that public key to the server's `authorized_keys` (restricted: no port/agent/X11 forwarding, no pty).
- About once a day the app asks `https://registry.npmjs.org/photostructure/stable` so the **Update** button can appear. **Update** runs `npx --yes photostructure@stable`, which installs whatever npm's `stable` tag currently points to, after you confirm.
- Paths and hashes appear in the UI and log; they are not uploaded by this tool.

Do not commit your photo library, `settings.toml`, `.photostructure` folders, or SSH keys to GitHub.

## Requirements

- Windows
- [Node.js](https://nodejs.org/)
- [PhotoStructure for Node](https://photostructure.com/server/photostructure-for-node/)
- A PhotoStructure library (the app can start the local web server, too)
- Python 3.11+ including Tkinter, which ships with the official Python 3 Windows installer.

Python packages: see [requirements.txt](requirements.txt). Preview needs Pillow 13+. The Sun Valley ttk theme uses `sv-ttk`, `darkdetect` (system light/dark), and `pywinstyles` (Windows title bar). A GIF copy of Sun Valley lives in `sv_gif/` so ttk controls stay usable while resizing. The rest of the app runs without those extras.

## Run

```text
pip install -r requirements.txt
python keep-or-delete-with-photostructure.py
```

`keep-or-delete-with-photostructure.cmd` is a launcher shortcut. Copy it to the Desktop, Downloads, or anywhere else. It finds `keep-or-delete-with-photostructure.py` next to the `.cmd`, then in `%USERPROFILE%\keep-or-delete-with-photostructure\`. It prefers `pythonw.exe` so no console window stays open. It sets `NoDefaultCurrentDirectoryInExePath=1` so Windows does not run a `python.exe` from the current folder.

If auto-discovery fails, set `PHOTOSTRUCTURE` to a `photostructure` executable or `photostructure.js`. Otherwise the tool uses `photostructure` on `PATH`, then the newest `%LOCALAPPDATA%\npm-cache\_npx\*\node_modules\photostructure\photostructure.js`.

## Evaluate notes

- Skips directories named `.photostructure` and files named `thumbs.db`, `desktop.ini`, `.ds_store`.
- No size or extension filter: a tiny JPEG or a text file can still appear, then error if PhotoStructure cannot hash it.
- A no-match only means that file's hashes are not in the library. A JPEG of the same scene with different hashes is not a match. It does not prove the library scan is complete.
- A yellow banner can appear when the newest PhotoStructure sync report lists skipped or failed items. Open System Activity from that banner.
- Recycle Bin: Windows may permanently delete files on a network or removable drive. The app warns when that looks likely, and asks Windows to warn too (`FOF_WANTNUKEWARNING`).

Stop the web server from this app before **Update**, so `npx` is not replacing files in use.

## Sun Valley (`sv_gif/`)

`sv_gif/` is a GIF-based overlay of [Sun-Valley-ttk-theme](https://github.com/rdbende/Sun-Valley-ttk-theme) (MIT). PNG sprites from upstream are slow to composite on Windows Tk; this copy uses GIF spritesheets. rdbende's license is in `sv_gif/LICENSE`.

## Disclaimer

No warranty. Hash matching can miss near-duplicates and can match unrelated images. Confirm before you delete anything. PhotoStructure is a trademark of its owner.
