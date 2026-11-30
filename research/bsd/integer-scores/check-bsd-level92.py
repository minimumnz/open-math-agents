#!/usr/bin/env python3
"""Build the curve 92b1 proof with the research bundle and Yamaguchi's class field theory."""
import argparse
import concurrent.futures
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

CFT_REVISION = "2930b56f4b5c33ddab9ef91a45a4811d6f7a683f"
MODEL_MODULE = "BSDRankZeroIsogenyClass"
CURVE_MODULE = "BSDLevel92Certified"
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)
THEOREMS = [
    "BSDUnramifiedPrincipalDegree.degree_one",
    "BSDLevel92Certified.principal_splits",
    "BSDLevel92Certified.splitting",
    "BSDLevel92Certified.prime_powers",
    "BSDLevel92Certified.weakBSD",
    "BSDLevel92Certified.rank_and_order",
]
NEW_MODULES = [
    "BSDDiscriminant23Unramified", "BSDDiscriminant23Galois", "BSDDiscriminant23PrimeIdeal",
    "BSDLevel92PrincipalDegree", "BSDUnramifiedRayIdeal", "BSDUnramifiedPrincipalDegree", CURVE_MODULE,
]


def module_path(root, name, suffix):
    return root.joinpath(*name.split(".")).with_suffix(suffix)


def save_changed(path, data):
    if not path.exists() or path.read_bytes() != data:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def rank_model_source(original):
    # Only the congruent-number rank-zero results use the earlier Coates–Wiles
    # class field library. Keep all definitions and proofs used by the curve.
    if hashlib.sha256(original).hexdigest() != "6102f7f68ffd0ebaa757952908ed58b039e4388ebf5723fc17cf5ecf210d1e09":
        raise ValueError("Unexpected source for the historical rank and isogeny model")
    s = original.decode().replace("import BSDTunnellConclusion",
        "import BSDCentralValueAlgorithm\nimport BSDQuarticInfinite8\nimport BSDCentralMagnitude")
    s = s[:s.index("theorem congruent {")] + s[s.index("/-- The rational rank and the central orders"):]
    s = s[:s.index("theorem rank_zero_of_j")] + s[s.index("theorem all_ranks_iff"):]
    return s.encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="Left to Solve checkout used to prepare the research bundle")
    parser.add_argument("class_field_theory", type=Path, help="Local checkout of the pinned ClassFieldTheory revision")
    parser.add_argument("--project", type=Path, help="Pinned formal-conjectures project")
    parser.add_argument("--base", type=Path, help="Existing check-bsd-sampling and bsd-tunnell-assembly output")
    parser.add_argument("--build", type=Path, help="Separate output directory for the combined proof")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    repo = args.repository.resolve()
    project = (args.project or repo / ".oma/formal-conjectures").resolve()
    base = (args.base or repo / ".oma/research/bsd-euler").resolve()
    build = (args.build or repo / ".oma/research/bsd-level92").resolve()
    research = Path(__file__).resolve().parent
    cft = args.class_field_theory.resolve()
    revision = subprocess.check_output(["git", "-C", cft, "rev-parse", "HEAD"], text=True).strip()
    if revision != CFT_REVISION:
        parser.error("ClassFieldTheory must be checked out at " + CFT_REVISION)
    subprocess.run(["git", "-C", cft, "diff", "--quiet", "HEAD", "--", "Lean4"], check=True)
    if not (base / "BSDLevel92SplitEuler.olean").is_file():
        parser.error("Prepare the research bundle with check-bsd-sampling.sh and bsd-tunnell-assembly.py first")
    if base == build:
        parser.error("The combined proof uses its own build directory")
    sources = build / "src"
    library = build / "lib"
    logs = build / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((research / "bsd-tunnell-manifest.json").read_text())
    expected = {m["name"]: m["sha256"] for m in manifest["modules"]}
    model = sources / (MODEL_MODULE + ".lean")
    save_changed(model, rank_model_source((research / (MODEL_MODULE + ".lean")).read_bytes()))

    @functools.lru_cache(None)
    def source(name):
        path = module_path(cft / "Lean4", name, ".lean")
        if path.is_file():
            return path, cft / "Lean4"
        if name == MODEL_MODULE:
            return model, sources
        path = module_path(research, name, ".lean")
        if path.is_file():
            return path, research
        return None

    @functools.lru_cache(None)
    def imports(name):
        item = source(name)
        return IMPORT.findall(item[0].read_text()) if item else []

    @functools.lru_cache(None)
    def rebuild(name):
        if name == MODEL_MODULE or name in NEW_MODULES:
            return True
        item = source(name)
        if not item:
            return False
        if item[1] == cft / "Lean4":
            return True
        return any(rebuild(dep) for dep in imports(name))

    graph = {}

    def visit(name):
        if name in graph:
            return
        item = source(name)
        if not item:
            raise ValueError("Missing source for " + name)
        if name != MODEL_MODULE and name in expected:
            if hashlib.sha256(item[0].read_bytes()).hexdigest() != expected[name]:
                raise ValueError("Historical source checksum mismatch for " + name)
        graph[name] = [dep for dep in imports(name) if rebuild(dep)]
        for dep in graph[name]:
            visit(dep)

    visit(CURVE_MODULE)
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(library), str(base), libs])}
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=project, text=True).strip()
    checker = str(Path(lean).with_name("leanchecker"))

    def compile_one(name):
        src, root = source(name)
        obj = module_path(library, name, ".olean")
        inputs = [src, *[module_path(library, dep, ".olean") for dep in graph[name]]]
        for dep in imports(name):
            dep_obj = module_path(base, dep, ".olean")
            if dep not in graph[name] and dep_obj.is_file():
                inputs.append(dep_obj)
        if obj.is_file() and obj.stat().st_mtime >= max(p.stat().st_mtime for p in inputs):
            return
        obj.parent.mkdir(parents=True, exist_ok=True)
        temp = obj.with_suffix(".tmp.olean")
        log = logs / (name + ".log")
        with log.open("w") as out:
            cmd = [lean, "-j2", "-DmaxHeartbeats=8000000", "--root=" + str(root), "-o", temp, src]
            if subprocess.run(cmd, env=env, cwd=project, stdout=out, stderr=out).returncode:
                raise RuntimeError(f"Lean failed in {name}. See {log}")
        temp.replace(obj)

    done, pending, running = set(), set(graph), {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            for name in sorted(pending):
                if len(running) >= args.jobs:
                    break
                if set(graph[name]) <= done:
                    running[pool.submit(compile_one, name)] = name
                    pending.remove(name)
            if not running:
                raise RuntimeError("Cycle in imports")
            finished, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for task in finished:
                name = running.pop(task)
                task.result()
                done.add(name)
                if len(done) % 50 == 0 or name in NEW_MODULES:
                    print(f"[{len(done)}/{len(graph)}] {name}", flush=True)
    for name in NEW_MODULES:
        subprocess.run([checker, "-v", name], env=env, cwd=project, check=True)
    audit = sources / "AuditLevel92.lean"
    save_changed(audit, ("import " + CURVE_MODULE + "\n" +
        "".join("#print axioms " + name + "\n" for name in THEOREMS)).encode())
    result = subprocess.check_output([lean, "-j2", audit], env=env, cwd=project, text=True)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in THEOREMS:
        match = re.search(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$", result, re.M)
        if not match or set(match.group(1).split(", ")) - allowed:
            raise RuntimeError("Axiom audit failed for " + name + "\n" + result)
        print(match.group(0))


if __name__ == "__main__":
    main()
