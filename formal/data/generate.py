"""Prepare literal input for the Lean verifier in ../.build.

The numbers computed here are candidate witnesses. Their required
mathematical properties are verified in Lean.
"""
from pathlib import Path
import hashlib
import io
import lzma
import sys

formal = Path(__file__).resolve().parents[1]
target = formal / ".build"
target.mkdir(exist_ok=True)
sys.path.insert(0, str(formal.parent / "colors"))
import catalog

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")

out = io.StringIO()
catalog.write(out)
index = out.getvalue()
assert hashlib.sha256(index.encode("ascii")).hexdigest() == \
    "8b2b022647a80e82ef2845c192e6968164a64b33911bede53febcf7f19a349aa"
data = lzma.decompress((formal.parent / "colors" / "charges.xz").read_bytes())
assert len(data) == 19725688 and hashlib.sha256(data).hexdigest() == \
    "8d3bf4d91d878fb3a90a2e4ba4f587edc480a75c3dd740c87690ee4b1963217b"
(target / "rows.txt").write_text(index, encoding="ascii")
(target / "certificate.hex").write_text(data.hex(), encoding="ascii")
print(len(catalog.GROUP), "frames,", index.count("\n")-1, "rows,", len(data), "bytes")
