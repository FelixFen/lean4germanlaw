#!/usr/bin/env python3
"""Check that the inputs to the verification run still match its starting snapshot."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re


def archive_paths(value):
    if isinstance(value, str) and value.startswith(("sources/originals/", "sources/extracts/")):
        path = Path(value)
        if path.is_file():
            yield path
    elif isinstance(value, dict):
        for child in value.values():
            yield from archive_paths(child)
    elif isinstance(value, list):
        for child in value:
            yield from archive_paths(child)


def module_path(name):
    return Path(*name.split(".")).with_suffix(".lean")


def input_digests():
    manifests = [Path("sources/manifest.json"), *sorted(Path("sources/packages").glob("*.json"))]
    pending = [
        Path(name)
        for name in (
            "GermanLegalLean.lean",
            "Main.lean",
            "TaxMain.lean",
            "TaxCatalog.lean",
            "GermanLegalLean/Verification/Trust.lean",
            "GermanLegalLean/Verification/PackageCounterexamples.lean",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
        )
    ]
    pending.extend(manifests)
    pending.extend(path for path in Path("sources/tax").rglob("*") if path.is_file())
    pending.extend(Path("GermanLegalLean/Verification/Tax").glob("*.lean"))
    pending.extend(path for path in Path("scripts").iterdir() if path.suffix in {".sh", ".py"} and path.is_file())
    for path in manifests:
        manifest = json.loads(path.read_text(encoding="utf-8"))
        pending.extend(archive_paths(manifest))
        if "leanModule" in manifest:
            pending.append(module_path(manifest["leanModule"]))
        pending.extend(module_path(name) for name in manifest.get("proofModules", []))
    digests = {}
    while pending:
        path = pending.pop()
        if str(path) in digests:
            continue
        data = path.read_bytes()
        digests[str(path)] = sha256(data).hexdigest()
        if path.suffix == ".lean":
            for name in re.findall(r"^import[ \t]+([A-Za-z0-9_.]+)", data.decode(), re.MULTILINE):
                dependency = module_path(name)
                if dependency.is_file():
                    pending.append(dependency)
    return digests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("capture", "check"))
    parser.add_argument("snapshot", type=Path)
    args = parser.parse_args()
    current = input_digests()
    if args.command == "capture":
        args.snapshot.write_text(json.dumps(current, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    else:
        previous = json.loads(args.snapshot.read_text(encoding="utf-8"))
        changed = sorted(name for name in current.keys() | previous.keys() if current.get(name) != previous.get(name))
        if changed:
            raise SystemExit("Während der Prüfung geänderte Eingaben:\n" + "\n".join(changed))
        print(f"{len(current)} Prüfeingaben stimmen mit dem Start des Laufs überein.")


if __name__ == "__main__":
    main()
