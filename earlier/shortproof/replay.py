"""Supplementary direct word and reverse path checks."""
from hashlib import sha256
import lzma
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent / 'proof'


def run(work):
    folder = Path(work)
    catalog, prices = folder / 'catalog', folder / 'prices'
    with catalog.open('wb') as out:
        subprocess.run([sys.executable, '-B', str(PROOF / 'catalog.py')], stdout=out, check=True)
    prices.write_bytes(lzma.decompress((PROOF / 'charges.xz').read_bytes()))
    if sha256(catalog.read_bytes()).hexdigest() != '8b2b022647a80e82ef2845c192e6968164a64b33911bede53febcf7f19a349aa':
        raise ValueError('Wrong catalog')
    if sha256(prices.read_bytes()).hexdigest() != 'ca00421f44f8b90134745d67b4364037afa7238e606ab1accca0130aa2740e4f':
        raise ValueError('Wrong integer file')
    for name in ['final_rules', 'many_rings', 'main', 'long', 'many_exact']:
        print('Running', name, flush=True)
        binary = folder / name
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++20', '-O3',
                        str(HERE / (name+'.cpp')), '-o', str(binary)], check=True)
        subprocess.run([str(binary),str(catalog),str(prices)], check=True)
    print('All supplementary tests passed.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        run(tmp)

