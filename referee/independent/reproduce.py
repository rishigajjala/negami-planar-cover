#!/usr/bin/env python3
"""Replay the independent integer checks against the supplemental table."""
from argparse import ArgumentParser
from hashlib import sha256
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TABLE = HERE.parent.parent / "proof" / "charges.xz"
EXPECTED = "0c38b97db2bc624dc3371583c1413059510086623c3b8b79edc3e64ea5531f2b"


def replay(work, independent):
    digest = sha256(TABLE.read_bytes()).hexdigest()
    if digest != EXPECTED:
        raise ValueError("Incorrect SHA-256 of compressed certificate")
    print("Compressed table SHA-256", digest, flush=True)
    raw = work / "table.bin"
    with lzma.open(TABLE) as source, raw.open("wb") as target:
        shutil.copyfileobj(source, target)
    if raw.stat().st_size != 93009062:
        raise ValueError("Unexpected uncompressed table size")
    print("Decompressed", raw.stat().st_size, "bytes.", flush=True)
    binary = work / "reproduce"
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
         "-pedantic", str(HERE / "reproduce.cpp"), "-o", str(binary)],
        check=True, env={**os.environ, "TMPDIR": str(work)}
    )
    subprocess.run([str(binary), str(raw), "sorted" if independent else "paper"],
                   check=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--independent-order", action="store_true",
                        help="use ascending token order and omit isolated layer copies")
    args = parser.parse_args()
    scratch = os.environ.get("REPRO_SCRATCH")
    if scratch:
        directory = Path(scratch).resolve()
        directory.mkdir(parents=True, exist_ok=True)
        replay(directory, args.independent_order)
    else:
        with tempfile.TemporaryDirectory(prefix="negami-independent-") as tmp:
            replay(Path(tmp), args.independent_order)
