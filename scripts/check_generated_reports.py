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


def matches_head(committed, generated):
    compressed = committed.suffix == ".gz"
    with generated.open("rb") as regenerated:
        actual = digest(regenerated, compressed)
    with subprocess.Popen(
        ["git", "show", f"HEAD:{committed.relative_to(ROOT).as_posix()}"], cwd=ROOT,
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    ) as original:
        expected = digest(original.stdout, compressed)
        return original.wait() == 0 and expected == actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", choices=("bgb", "hgb", "hgb-visual"))
    parser.add_argument("--generated-dir", type=Path, help="directory containing the regenerated files")
    args = parser.parse_args()
    if args.report == "hgb-visual":
        directory = ROOT / "web/data"
        files = ["hgb-10.json", "hgb-corpus.json.gz", "hgb-case-evidence.json.gz"]
    else:
        law = args.report
        directory = ROOT / "reports"
        files = [f"{law}-inventar.json", f"{law}-pakete.json", f"{law}-pakete-faelle.json.gz",
                 "fassungsvergleich.json" if law == "bgb" else "hgb-fassungsvergleich.json"]
    generated = args.generated_dir or directory
    stale = []
    for name in files:
        committed = directory / name
        try:
            matches = matches_head(committed, generated / name)
        except (OSError, EOFError):
            matches = False
        if not matches:
            stale.append(committed.relative_to(ROOT).as_posix())
    if stale:
        parser.exit(1, "Berichte fehlen im Commit oder sind nicht aktuell. Neu erzeugen und einchecken:\n"
                    + "".join(f"  {path}\n" for path in stale))
    print(f"{args.report.upper()}: {len(files)} neu erzeugte Berichte stimmen mit HEAD überein.")


if __name__ == "__main__":
    main()
