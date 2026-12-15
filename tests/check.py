"""Run supplementary cross-checks on the catalog, masks and face search."""
import lzma
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PRIMARY = HERE.parent / "colors"
sys.path.insert(0, str(PRIMARY))

import verify


def main(work):
    def run(*args):
        subprocess.run(args, check=True, cwd=work)

    index = work / "catalog.txt"
    data = work / "charges"
    with index.open("w", encoding="ascii", newline="\n") as f:
        verify.catalog.write(f)
    verify.digest(index, verify.INDEX_SHA)
    verify.digest(verify.ARCHIVE, verify.XZ_SHA)
    data.write_bytes(lzma.decompress(verify.ARCHIVE.read_bytes()))
    verify.digest(data, verify.TABLE_SHA)

    for name in ["incidence.py", "maps.py"]:
        run(sys.executable, "-B", HERE / name)

    for name, arguments in [("phases", [index]), ("attack", [])]:
        compiler = os.environ.get("CXX", "c++")
        binary = work / name
        run(compiler, "-std=c++20", "-O2", "-Wall", "-Wextra", "-pedantic",
            "-fsanitize=undefined", "-fno-sanitize-recover=all", HERE / (name + ".cpp"),
            "-o", binary)
        run(binary, *arguments)
    print("All supplementary tests passed.")


if __name__ == "__main__":
    if not __debug__ or sys.byteorder != "little":
        raise SystemExit("Use little-endian Python with assertions enabled.")
    with TemporaryDirectory() as tmp:
        main(Path(tmp))
