#!/usr/bin/env python3
"""Replay the graph reduction in Nanoda and Lean's paranoid checker."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
ROTATION_THEOREM = "Negami.no_cover_of_checks"
REAL_THEOREM = "Negami.Plane.no_embedding_of_checks"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
ROWS = "8b2b022647a80e82ef2845c192e6968164a64b33911bede53febcf7f19a349aa"
CERTIFICATE = "8d3bf4d91d878fb3a90a2e4ba4f587edc480a75c3dd740c87690ee4b1963217b"


def report(s):
    print(s, flush=True)


def inspect_export(path, target):
    """Check names, the axiom list, and the two embedded data literals."""
    digest = sha256()
    names = {0: ""}
    axioms = []
    theorem = False
    cert_id = None
    row_exprs = set()
    found_rows = False
    found_cert = False
    with path.open("rb") as stream:
        for n, line in enumerate(stream, start=1):
            digest.update(line)
            if n == 1:
                report(json.loads(line)["meta"])
            # The exporter emits a child before any application using it.
            # Follow the catalog string through the parsing expression.
            if row_exprs and not found_rows and b'"app":' in line:
                expr = json.loads(line)
                if (expr["app"]["fn"] in row_exprs or
                        expr["app"]["arg"] in row_exprs):
                    row_exprs.add(expr["ie"])
                continue
            if not any(k in line for k in (
                    b'"in":', b'"def":', b'"axiom":', b'"thm":', b'"strVal":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                tag = obj.get("str", obj.get("num"))
                prefix = names[tag["pre"]]
                suffix = str(tag.get("str", tag.get("i")))
                names[obj["in"]] = prefix + "." + suffix if prefix else suffix
            elif "axiom" in obj:
                axioms.append(names[obj["axiom"]["name"]])
            elif "thm" in obj:
                theorem |= names[obj["thm"]["name"]] == target
            elif "strVal" in obj:
                s = obj["strVal"]
                if len(s) == 47039 and sha256(s.encode("ascii")).hexdigest() == ROWS:
                    row_exprs.add(obj["ie"])
                if len(s) == 39451376 and sha256(bytes.fromhex(s)).hexdigest() == CERTIFICATE:
                    cert_id = obj["ie"]
            elif "def" in obj:
                decl = obj["def"]
                name = names[decl["name"]]
                if name == "Negami.Concrete.rows":
                    found_rows = decl["value"] in row_exprs
                if name == "Negami.Concrete.certificate":
                    found_cert = decl["value"] == cert_id
    if not theorem:
        raise RuntimeError(f"Export lacks theorem {target}")
    if sorted(axioms) != sorted(AXIOMS):
        raise RuntimeError(f"Unexpected axiom set {axioms}")
    if not (found_rows and found_cert):
        raise RuntimeError("The exported input literals do not match the catalog and table")
    report(f"Exported theorem {target}")
    report(f"Export has {n} records, {path.stat().st_size} bytes")
    report(f"Export SHA-256 {digest.hexdigest()}")
    report(f"Catalog SHA-256 {ROWS}")
    report(f"Decoded table SHA-256 {CERTIFICATE}")
    report(f"Export axioms {axioms}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=ROOT / ".build",
                        help="Directory containing Reduction.olean and its imports")
    parser.add_argument("--nanoda-only", action="store_true",
                        help="Skip the second replay in leanchecker-paranoid")
    parser.add_argument("--mathlib", type=Path, metavar="CHECKOUT",
                        help="Audit the geometric realization theorem instead.")
    args = parser.parse_args()
    module, target = ("PartiteReduction", REAL_THEOREM) if args.mathlib else (
        "Reduction", ROTATION_THEOREM)
    build = args.build.resolve()
    if not (build / (module + ".olean")).is_file():
        parser.error(f"{build} lacks {module}.olean. See README.md for build instructions.")
    if hasattr(os, "nice"):
        os.nice(18)
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1",
               RAYON_NUM_THREADS="1", ELAN_TOOLCHAIN=toolchain)
    if args.mathlib:
        root = args.mathlib.resolve()
        paths = [pkg / ".lake/build/lib/lean" for pkg in sorted((root / ".lake/packages").iterdir())]
        paths.append(root / ".lake/build/lib/lean")
        env["LEAN_PATH"] += os.pathsep + os.pathsep.join(str(p) for p in paths if p.is_dir())
    version = subprocess.check_output(["lean", "--version"], text=True, env=env)
    if f"version {toolchain.split(':v')[-1]}," not in version:
        raise RuntimeError(f"Expected {toolchain}, got {version.strip()}")
    report(version.strip())
    home = Path(subprocess.check_output(
        ["lean", "--print-prefix"], text=True, env=env).strip()) / "bin"

    def run(tool, *params, out=None):
        start = time.monotonic()
        executable = home / tool
        checksum = sha256(executable.read_bytes()).hexdigest()
        report(f"Running {tool}, executable SHA-256 {checksum}")
        subprocess.run([str(executable), *params], stdout=out, env=env, check=True)
        report(f"Completed {tool} in {time.monotonic() - start:.1f}s")

    with tempfile.TemporaryDirectory(prefix="negami-audit-") as tmp:
        scratch = Path(tmp)
        doc = scratch / (module + ".ndjson")
        with doc.open("wb") as f:
            run("leanexport", module, "--", target, out=f)
        inspect_export(doc, target)
        config = {
            "export_file_path": str(doc),
            "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "pp_declars": [target],
            "pp_options": {"proofs": False},
            "print_success_message": True,
        }
        cfg = scratch / "nanoda.json"
        cfg.write_text(json.dumps(config), encoding="utf-8")
        run("nanoda_bin", cfg)
        if not args.nanoda_only:
            run("leanchecker-paranoid", "--from-export", doc)
    report("Requested rechecks passed. The numerical verification remains a hypothesis here.")


if __name__ == "__main__":
    main()
