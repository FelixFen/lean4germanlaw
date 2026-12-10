#!/usr/bin/env python3
"""Compare regenerated explorer inputs with the committed reports."""

import argparse
import contextlib
import gzip
import hashlib
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CHUNK = 1024 * 1024


def digest(stream, compressed):
    checksum = hashlib.sha256()
    wrapper = gzip.GzipFile(fileobj=stream) if compressed else contextlib.nullcontext(stream)
    with wrapper as payload:
        for chunk in iter(lambda: payload.read(CHUNK), b""):
            checksum.update(chunk)
    return checksum.digest()


def matches_head(path):
    compressed = path.suffix == ".gz"
    with path.open("rb") as regenerated:
        actual = digest(regenerated, compressed)
    with subprocess.Popen(
        ["git", "show", f"HEAD:{path.relative_to(ROOT).as_posix()}"], cwd=ROOT,
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    ) as original:
        expected = digest(original.stdout, compressed)
        return original.wait() == 0 and expected == actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("law", choices=("bgb", "hgb"))
    law = parser.parse_args().law
    files = [f"{law}-inventar.json", f"{law}-pakete.json", f"{law}-pakete-faelle.json.gz",
             "fassungsvergleich.json" if law == "bgb" else "hgb-fassungsvergleich.json"]
    stale = []
    for name in files:
        try:
            matches = matches_head(ROOT / "reports" / name)
        except (OSError, EOFError):
            matches = False
        if not matches:
            stale.append(f"reports/{name}")
    if stale:
        parser.exit(1, "Berichte fehlen im Commit oder sind nicht aktuell. Neu erzeugen und einchecken:\n"
                    + "".join(f"  {path}\n" for path in stale))
    print(f"{law.upper()}: {len(files)} neu erzeugte Berichte stimmen mit HEAD überein.")


if __name__ == "__main__":
    main()
