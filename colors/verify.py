"""Reconstruct the geometry, verify the data digests and run all inequalities."""
import argparse
from hashlib import sha256
import lzma
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import catalog

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "charges.xz"
INDEX_SHA = "8b2b022647a80e82ef2845c192e6968164a64b33911bede53febcf7f19a349aa"
XZ_SHA = "6229dceaee623a01264bbe604ce9ac05bee187ceecb802c10047b0bf802c794d"
TABLE_SHA = "8d3bf4d91d878fb3a90a2e4ba4f587edc480a75c3dd740c87690ee4b1963217b"


def digest(path, expected):
    actual = sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise ValueError("Unexpected SHA-256 for " + path.name)
    print(actual, path.name, flush=True)


def verify(work, compiler, sanitize):
    index, data, exe = (work / name for name in ("catalog.txt", "charges.bin", "verify"))
    with index.open("w", encoding="ascii", newline="\n") as f:
        catalog.write(f)
    digest(index, INDEX_SHA)
    digest(ARCHIVE, XZ_SHA)
    data.write_bytes(lzma.decompress(ARCHIVE.read_bytes()))
    digest(data, TABLE_SHA)
    options = (["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
               if sanitize else ["-O3"])
    subprocess.run([compiler, "-std=c++20", "-Wall", "-Wextra", "-pedantic",
                    *options, str(HERE / "main.cpp"), "-o", str(exe)], check=True, cwd=work)
    subprocess.run([str(exe), str(index), str(data)], check=True, cwd=work)


if __name__ == "__main__":
    if not __debug__ or sys.byteorder != "little":
        raise SystemExit("Use Python with assertions enabled on a little-endian system.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true", help="enable the undefined behavior sanitizer")
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        verify(Path(directory), args.cxx, args.sanitize)
