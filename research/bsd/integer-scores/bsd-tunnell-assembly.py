#!/usr/bin/env python3
"""Rebuild the shared Coates–Wiles tree from immutable, attributed Lean sources."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from urllib.request import urlopen


def digest(data):
    return hashlib.sha256(data).hexdigest()


def materialize(module, directory, repository, snapshot, research):
    dest = (directory / Path(*module["name"].split("."))).with_suffix(".lean")
    if "url" in module and dest.is_file() and digest(dest.read_bytes()) == module["sha256"]:
        return dest
    if "file" in module:
        contents = (research / module["file"]).read_bytes()
    elif "source" in module or "url" in module:
        if "url" in module:
            with urlopen(module["url"], timeout=60) as response:
                original = response.read()
            if digest(original) != module["source_sha256"]:
                raise ValueError("Upstream checksum mismatch in " + module["name"])
        else:
            original = subprocess.check_output(
                ["git", "-C", str(repository), "show", snapshot + ":" + module["source"]]
            )
        lines = original.decode().splitlines(keepends=True)
        for start, stop, replacement in reversed(module["edits"]):
            lines[start:stop] = replacement.splitlines(keepends=True)
        contents = "".join(lines).encode()
    else:
        contents = module["text"].encode()
    if digest(contents) != module["sha256"]:
        raise ValueError("Source checksum mismatch in " + module["name"])
    dest.parent.mkdir(parents=True, exist_ok=True)
    if not dest.exists() or dest.read_bytes() != contents:
        dest.write_bytes(contents)
    return dest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="Left to Solve git checkout")
    parser.add_argument("--project", type=Path, help="Pinned formal-conjectures checkout")
    parser.add_argument("--build", type=Path, help="Build directory populated by check-bsd-sampling.sh")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--prepare-only", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    repo = args.repository.resolve()
    project = (args.project or repo / ".oma/formal-conjectures").resolve()
    build = (args.build or repo / ".oma/research/bsd-euler").resolve()
    research = Path(__file__).resolve().parent
    manifest = json.loads((research / "bsd-tunnell-manifest.json").read_text())
    src = build / "tunnell-src"
    logs = build / "tunnell-logs"
    logs.mkdir(parents=True, exist_ok=True)
    modules = {m["name"]: m for m in manifest["modules"]}
    sources = {k: materialize(m, src, repo, manifest["upstream"], research) for k, m in modules.items()}
    if args.prepare_only:
        print(f"Verified {len(modules)} module sources from {manifest['upstream']}")
        return
    libs = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=project, text=True).strip()
    env = {**os.environ, "LEAN_PATH": str(build) + os.pathsep + libs}

    def obj(name):
        return (build / Path(*name.split("."))).with_suffix(".olean")

    def compile_one(name):
        outputs = obj(name)
        outputs.parent.mkdir(parents=True, exist_ok=True)
        inputs = [sources[name], *(obj(dep) for dep in modules[name]["imports"])]
        if outputs.exists() and outputs.stat().st_mtime >= max(p.stat().st_mtime for p in inputs):
            return
        log = logs / (name + ".log")
        command = [lean, "-j2", "--root=" + str(src), "-o", str(outputs), str(sources[name])]
        with log.open("w") as out:
            result = subprocess.run(command, cwd=project, env=env, stdout=out, stderr=out)
        if result.returncode:
            raise RuntimeError(f"Lean failed in {name}. See {log}.")

    pending = set(modules)
    done = set()
    running = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            for name in sorted(pending, key=lambda n: (not n.startswith("OMAReductions."), len(n), n)):
                if len(running) >= args.jobs:
                    break
                local_deps = set(modules[name]["imports"]) & modules.keys()
                if local_deps <= done:
                    pending.remove(name)
                    running[pool.submit(compile_one, name)] = name
            if not running:
                raise ValueError("Cycle in module dependencies")
            completed, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for task in completed:
                name = running.pop(task)
                task.result()
                done.add(name)
                print(f"[{len(done)}/{len(modules)}] {name}", flush=True)

    check = src / "AuditTunnell.lean"
    check.write_text("".join("import " + name + "\n" for name in manifest["audit_imports"]) +
                     "\n/-! Audit the assembled theorems. -/\n" +
                     "".join("#print axioms " + name + "\n" for name in manifest["audit"]))
    result = subprocess.run([lean, "-j2", str(check)], cwd=project, env=env, capture_output=True, text=True)
    print(result.stdout, end="")
    if result.returncode:
        sys.exit(result.returncode)
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    for name in manifest["audit"]:
        prefix = "'" + name + "' depends on axioms: ["
        lines = [line for line in result.stdout.splitlines() if line.startswith(prefix) and line.endswith("]")]
        if len(lines) != 1 or set(lines[0][len(prefix):-1].split(", ")) - permitted:
            sys.exit("Axiom audit failed for " + name)


if __name__ == "__main__":
    main()
