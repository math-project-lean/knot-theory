"""Check the pinned sources, restoring large files from local gzip copies when needed."""
import argparse
import gzip
import hashlib
from pathlib import Path, PurePosixPath
import re
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / "clean_build"
PACKED = ROOT / "packed"
MANIFEST = ROOT / "SOURCES.sha256"
PIN = "94c6b9c0f2ab750487095e71dbc462d4de1e2b0f86268a7af79e32533b9c74ab"


def require(test, message):
    if not test:
        raise ValueError(message)


def sources():
    data = MANIFEST.read_bytes()
    require(hashlib.sha256(data).hexdigest() == PIN, "unexpected source manifest")
    rows = {}
    for line in data.decode("utf-8").splitlines():
        sig, name = line.split("  ", 1)
        path = PurePosixPath(name)
        require(re.fullmatch("[a-f0-9]{64}", sig) and name not in rows and str(path) == name
                and not path.is_absolute() and ".." not in path.parts and "\\" not in name
                and ":" not in name, "invalid manifest row")
        rows[name] = sig
    require(len(rows) == 9250, "incorrect number of inputs")
    return rows


def verify_stream(source, expected, label, dest=None):
    h = hashlib.sha256()
    total = 0
    while True:
        block = source.read(1048576)
        if not block:
            break
        total += len(block)
        require(total <= 168266427, "unexpected size: " + label)
        h.update(block)
        if dest is not None:
            dest.write(block)
    require(h.hexdigest() == expected, "hash mismatch: " + label)


def check_path(path):
    require(path.resolve() == path and not path.is_symlink(), "linked path: " + str(path))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="only check, without writing files")
    args = parser.parse_args()
    rows = sources()
    check_path(PROJECT)
    check_path(PACKED)
    require(PROJECT.is_dir(), "missing clean_build directory")
    leaves = {f.relative_to(PROJECT).as_posix() for f in (PROJECT / "src").rglob("*") if f.is_file()}
    require(not (leaves - rows.keys()), "extra files under clean_build/src")
    pending = []
    bundles = set()
    for name, expected in rows.items():
        dest = PROJECT / name
        check_path(dest)
        packed = PACKED / (name + ".gz")
        if packed.exists():
            check_path(packed)
            bundles.add(packed)
            with gzip.open(packed, "rb") as fp:
                verify_stream(fp, expected, name)
        if dest.exists():
            with dest.open("rb") as fp:
                verify_stream(fp, expected, name)
        else:
            require(packed in bundles, "missing source: " + name)
            pending.append((name, expected, packed, dest))
    if PACKED.exists():
        require(bundles == {f for f in PACKED.rglob("*") if f.is_file()}, "unexpected packed file")
    if args.check:
        print(f"Verified {len(rows)} inputs, {len(pending)} still packed. No files changed.")
        return
    for name, expected, packed, dest in pending:
        dest.parent.mkdir(parents=True, exist_ok=True)
        check_path(dest)
        # Use an exclusive create, leaving existing files and local edits intact.
        with gzip.open(packed, "rb") as fp, dest.open("xb") as output:
            verify_stream(fp, expected, name, output)
        with dest.open("rb") as fp:
            verify_stream(fp, expected, name)
    print(f"Verified {len(rows)} inputs. Restored {len(pending)} files. Ready: clean_build")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, EOFError) as exc:
        sys.exit(str(exc))
