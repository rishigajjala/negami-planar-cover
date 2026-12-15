"""Rebuild the catalog, unpack the supplied integer table and verify it."""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import catalog

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / 'charges.xz'


def digest(path, expected):
    value = hashlib.sha256(path.read_bytes()).hexdigest()
    print(value, path.name, flush=True)
    if value != expected:
        raise ValueError('Unexpected SHA-256 for ' + str(path))


def run(directory, cpp, brute):
    disks, table, binary = (directory / s for s in ('catalog.txt', 'charges.bin', 'verify'))
    with disks.open('w', encoding='ascii', newline='\n') as f:
        catalog.write(f)
    digest(disks, '8b2b022647a80e82ef2845c192e6968164a64b33911bede53febcf7f19a349aa')
    digest(ARCHIVE, '0c38b97db2bc624dc3371583c1413059510086623c3b8b79edc3e64ea5531f2b')
    table.write_bytes(lzma.decompress(ARCHIVE.read_bytes()))
    digest(table, 'ca00421f44f8b90134745d67b4364037afa7238e606ab1accca0130aa2740e4f')
    subprocess.run([cpp, '-std=c++20', '-O3', '-Wall', '-Wextra', '-pedantic',
                    str(ROOT / 'main.cpp'), '-o', str(binary)], check=True)
    cmd = [str(binary), str(disks), str(table)]
    if brute:
        cmd.append('--brute')
    subprocess.run(cmd, check=True)


if __name__ == '__main__':
    if not __debug__ or sys.byteorder != 'little':
        raise SystemExit('Use Python with assertions enabled on a little-endian system')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--brute', action='store_true',
                        help='sum every four-port assignment explicitly')
    parser.add_argument('--cxx', default=os.environ.get('CXX', 'c++'))
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as d:
        run(Path(d), options.cxx, options.brute)
