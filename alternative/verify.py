#!/usr/bin/env python3
"""Build and run the alternative integer verifier on the color table."""
from hashlib import sha256
import lzma
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / "colors" / "charges.xz"
SIZE = 19_725_688
DIGEST = "8d3bf4d91d878fb3a90a2e4ba4f587edc480a75c3dd740c87690ee4b1963217b"


def replay(work):
    with lzma.open(TABLE) as stream:
        data = stream.read(SIZE + 1)
    if len(data) != SIZE or sha256(data).hexdigest() != DIGEST:
        raise ValueError("Unexpected length or SHA-256 of the uncompressed table")
    print("Uncompressed table SHA-256", DIGEST, flush=True)
    raw = work / "table.bin"
    raw.write_bytes(data)
    executable = work / "verify"
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
         "-pedantic", str(HERE / "verify.cpp"), "-o", str(executable)],
        cwd=work, check=True,
    )
    subprocess.run([str(executable), str(raw)], cwd=work, check=True)


if __name__ == "__main__":
    with TemporaryDirectory() as name:
        replay(Path(name))
