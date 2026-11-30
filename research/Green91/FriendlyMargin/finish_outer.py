"""Audit all 440 compiled interval proofs and compile the final theorem.

Run inside the pinned 'lake env' after compiling all generated OuterGroup files.
Each group must have its compiler output in the corresponding .log file.
"""
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
GROUPS = ROOT / "generated_outer"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def audit(log, names):
    records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    if set(names) != {name for name, _ in records} or len(names) != len(records):
        raise ValueError("incomplete or unexpected axiom report")
    for name, axioms in records:
        if set(axioms.replace(" ", "").replace("\n", "").split(",")) - AXIOMS:
            raise ValueError(f"unexpected axioms for {name}")
    if "error:" in log or "sorryAx" in log:
        raise ValueError("compiler diagnostics in axiom report")


def main():
    for group in range(88):
        src = GROUPS / f"OuterGroup{group:03d}.lean"
        if not src.with_suffix(".olean").is_file():
            raise FileNotFoundError(src.with_suffix(".olean"))
        names = [f"FriendlyGaussian.Box.leaf_{i:03d}" for i in range(5*group, 5*group+5)]
        try:
            audit(src.with_suffix(".log").read_text(), names)
        except ValueError as err:
            raise ValueError(f"{src.name}: {err}") from err
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(ROOT), str(GROUPS), env.get("LEAN_PATH", "")])
    src = GROUPS / "CheckedAssumption.lean"
    result = subprocess.run(["lean", "-DautoImplicit=false", "-o", str(src.with_suffix(".olean")), str(src)],
                            env=env, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    src.with_suffix(".log").write_text(result.stdout)
    if result.returncode:
        sys.stderr.write(result.stdout[-3000:])
        return result.returncode
    audit(result.stdout, ["FriendlyGaussian.checked_assumption_1_5", "FriendlyGaussian.checked_numerical_rate"])
    print("PASS: 440 interval proofs plus checked_assumption_1_5 and checked_numerical_rate")
    return 0


if __name__ == "__main__":
    sys.exit(main())
