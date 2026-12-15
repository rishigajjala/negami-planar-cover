#!/usr/bin/env python3
"""Replay the Lean proof in a new build directory, using only named sources."""

from __future__ import annotations

import argparse
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip()
MATHLIB_COMMIT = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
STANDARD = {"Std", "Lean"}
DIRS = ("words", "search", "weights", "catalog", "data", "fast", "cover",
        "map", "graph", "frontier", "slicing", "subdivision", "topology", "real")
IMPLEMENTATIONS = ("DiskTests", "LocalChecks", "NodeBound", "ConcreteTable", "FastData")
NATIVE = ("VerifiedDisks", "VerifiedLocal", "VerifiedNodes", "FastLocal", "FastRim",
          "FastMany", "FastBare", "FastOne", "FastTwo", "FastThree")
INPUTS = ("colors/catalog.py", "colors/charges.xz", "formal/lean-toolchain",
          "formal/data/generate.py")


def list_sources():
    sources = {}
    for folder in DIRS:
        for path in sorted((ROOT / folder).glob("*.lean")):
            if path.stem in sources:
                raise RuntimeError(f"Duplicate module {path.stem}")
            sources[path.stem] = path
    return sources


def dependencies(targets, sources):
    """Topological order for this repository's one-import-per-line modules."""
    order = {}
    active = set()

    def add(name):
        if name in order or name in STANDARD:
            return
        if name in active:
            raise RuntimeError(f"Cyclic import at {name}")
        active.add(name)
        text = sources[name].read_text(encoding="utf-8")
        for dep in re.findall(r"^import[ \t]+([A-Za-z0-9_]+)[ \t]*$", text, re.M):
            add(dep)
        active.remove(name)
        order[name] = None

    for target in targets:
        add(target)
    return list(order)


@contextmanager
def new_directory(keep):
    if keep is None:
        with tempfile.TemporaryDirectory(prefix="negami-lean-") as folder:
            yield Path(folder)
    else:
        work = keep.resolve()
        work.mkdir(parents=True, exist_ok=False)
        yield work


def mathlib_path(root):
    root = root.resolve()
    if (root / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise RuntimeError("The Mathlib checkout should be at v4.36.0")
    if (root / ".git").exists() and shutil.which("git"):
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                           cwd=root, text=True).strip()
        print(f"Mathlib HEAD {revision}", flush=True)
        if revision != MATHLIB_COMMIT:
            print(f"This differs from the recorded Mathlib revision {MATHLIB_COMMIT}.", flush=True)
    else:
        print(f"Mathlib revision unknown. Expected {MATHLIB_COMMIT}.", flush=True)
    packages = root / ".lake/packages"
    dirs = [pkg / ".lake/build/lib/lean" for pkg in sorted(packages.iterdir())]
    dirs.append(root / ".lake/build/lib/lean")
    for folder in ("Basic/Real/Basic", "Topology/Order/Compact", "Combinatorics/SimpleGraph/Basic"):
        if not (dirs[-1] / f"Mathlib/{folder}.olean").is_file():
            raise RuntimeError("Run the Mathlib cache command from README.md first")
    return os.pathsep.join(str(d) for d in dirs if d.is_dir())


def build(work, logic, target, mathlib):
    started = time.monotonic()
    sources = list_sources()
    names = dependencies([target], sources)
    impl = [] if logic else dependencies(IMPLEMENTATIONS, sources)
    if logic and set(NATIVE).intersection(names):
        raise RuntimeError("Numerical evaluation in the logic-only build")
    if not logic and (set(impl) | set(NATIVE)) - set(names):
        raise RuntimeError("Missing a required implementation or numerical check")
    for name in NATIVE:
        if not logic and set(dependencies([name], sources)) - set(impl) != {name}:
            raise RuntimeError(f"Incomplete library for {name}")
    files = [ROOT.parent / f for f in INPUTS] + [sources[n] for n in names]
    digest = hashlib.sha256()
    for src in sorted(files):
        rel = src.relative_to(ROOT.parent)
        dst = work / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        digest.update(str(rel).encode() + b"\0" + hashlib.sha256(dst.read_bytes()).digest())
    print(f"Replay script SHA-256 {hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}", flush=True)
    print(f"Input SHA-256 {digest.hexdigest()}", flush=True)
    print(f"Target {target}, {len(names)} Lean modules", flush=True)
    base = work / "formal"
    output = base / ".build"
    output.mkdir()
    env = dict(os.environ, LEAN_PATH=str(output), LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=TOOLCHAIN)
    if mathlib:
        env["LEAN_PATH"] += os.pathsep + mathlib_path(mathlib)
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=base, env=env)
    if f"version {TOOLCHAIN.split(':v')[-1]}," not in version:
        raise RuntimeError(f"Expected {TOOLCHAIN}, got {version}")
    print(version, end="", flush=True)
    if not logic:
        compiler = subprocess.check_output(["leanc", "--version"], cwd=base, env=env, text=True)
        print(compiler.splitlines()[0], flush=True)

    def run(*command):
        subprocess.run(command, cwd=base, env=env, check=True)

    def elapsed():
        return f"{time.monotonic() - started:.1f}s"

    run(sys.executable, "-B", "data/generate.py")
    library = output / ("libNegami.dylib" if sys.platform == "darwin" else "libNegami.so")
    flags = ["leanc", "-DLEAN_EXPORTING", "-fPIC", "-O3"]
    objects = []

    def compile_one(name, emit=False):
        path = sources[name].relative_to(ROOT)
        command = ["lean", "-j1", "-DwarningAsError=true", "-R", str(path.parent),
                   "-o", f".build/{name}.olean"]
        if emit:
            command.extend(["-c", f".build/{name}.c"])
        if name in NATIVE:
            command.append(f"--load-dynlib={library}")
        print(f"[{elapsed()}] {path}", flush=True)
        run(*command, str(path))
        if emit:
            obj = f".build/{name}.o"
            run(*flags, "-c", f".build/{name}.c", "-o", obj)
            objects.append(obj)

    for name in impl:
        compile_one(name, emit=True)
    if objects:
        print(f"[{elapsed()}] Linking the Lean implementations", flush=True)
        # Alternate C compilers also need the bundled support libraries.
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True,
                                         cwd=base, env=env).strip()
        run(*flags, "-shared", f"-L{prefix}/lib", *objects, "-o", str(library))
    logical = dependencies(["AuditPlaneLogic" if mathlib else "AuditLogic"], sources)
    for name in logical:
        if name not in impl:
            compile_one(name)
    print(f"[{elapsed()}] All logical implications checked.", flush=True)
    # Each numerical module only imports precompiled library modules.
    if not logic:
        for name in NATIVE:
            compile_one(name)
    for name in names:
        if name not in logical and name not in NATIVE and name not in impl:
            compile_one(name)
    print(f"[{elapsed()}] Checked {target}.", flush=True)
    if logic:
        print("The numerical hypothesis remains open in this logic-only run.", flush=True)
    else:
        print("Negami.no_planar_cover verified, including all native evaluations.", flush=True)
        if mathlib:
            print("Negami.Plane.no_curve_cover and Negami.Plane.no_embedding verified.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logic", action="store_true", help="Check the reduction only.")
    parser.add_argument("--keep", type=Path, help="Save the build under a new directory.")
    parser.add_argument("--mathlib", type=Path, metavar="CHECKOUT",
                        help="Also check continuous drawings, using this Mathlib v4.36.0 checkout.")
    args = parser.parse_args()
    if hasattr(os, "nice"):
        os.nice(15)
    target = "AuditLogic" if args.logic else "AuditFull"
    if args.mathlib:
        target = "AuditPlaneLogic" if args.logic else "AuditPlane"
    with new_directory(args.keep) as work:
        build(work, args.logic, target, args.mathlib)


if __name__ == "__main__":
    main()
