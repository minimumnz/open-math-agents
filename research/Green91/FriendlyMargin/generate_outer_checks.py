"""Emit Lean declarations for the fixed outer mesh. Python proposes enclosures;
every input, enclosure and final inequality is checked by Lean's kernel.
Run from the certificate directory. The output goes into generated_outer/.
"""
from fractions import Fraction
from pathlib import Path
import json
import fixed_outer as fixed

ROOT = Path(__file__).resolve().parent
DEST = ROOT / "generated_outer"
DENOM = 10**18
GROUP_SIZE = 5


def leaves(tree, lower, upper):
    if "box" in tree:
        yield lower, upper, *(-Fraction(tree["box"][key], 8192) for key in ("a", "b"))
    else:
        mid = (lower + upper) / 2
        yield from leaves(tree["split"]["left"], lower, mid)
        yield from leaves(tree["split"]["right"], mid, upper)


def frac(q):
    return f"({q.numerator}/{q.denominator})"


def box(interval):
    # Allow at least one decimal lattice unit on each side for the differing
    # order of interval operations in the Lean implementation.
    low = interval.lo * DENOM // fixed.SCALE - 1
    high = -((-interval.hi * DENOM) // fixed.SCALE) + 1
    return f"⟨{low}/10^18,{high}/10^18⟩"


def declaration(i, row):
    l, u, v, w = row
    left = fixed.joint(u, fixed.GAMMA + v)
    right = fixed.joint(1-l, fixed.GAMMA + w)
    inputs = " ".join(map(frac, row))
    boxes = " ".join(map(box, (*left, *right)))
    return (f"theorem leaf_{i:03d} : leafClaim {inputs} := by\n"
            f"  apply replay {boxes} <;> decide +kernel\n"
            f"#print axioms leaf_{i:03d}\n")


def assembly(tree, group_count):
    lines = [*(f"import OuterGroup{i:03d}" for i in range(group_count)),
             "import MeshAssembly", "import NumericalRate", "namespace FriendlyGaussian", "open Real Set"]
    indices = iter(range(440))

    def visit(node, lower, upper, number):
        name = f"range_{number}"
        if "box" in node:
            i = next(indices)
            a, b = (node["box"][k] for k in ("a", "b"))
            proof = (f"checkedBoxAt {a} {b} (by decide +kernel) "
                     f"(by decide +kernel) Box.leaf_{i:03d}")
        else:
            mid = (lower + upper) / 2
            left = visit(node["split"]["left"], lower, mid, 2*number)
            right = visit(node["split"]["right"], mid, upper, 2*number+1)
            proof = f"checkedSplit (m := {frac(mid)}) (by decide +kernel) {left} {right}"
        lines.append(f"private theorem {name} : CheckedRange {frac(lower)} {frac(upper)} :=\n  {proof}")
        return name

    root = visit(tree, Fraction(1, 1000), Fraction(49, 100), 1)
    lines += ["theorem checked_assumption_1_5 :",
              "    ∃ c, firstPeak c=0 ∧ (∀ η, firstPeak η=0 → η=c) ∧",
              "      ∀ γ∈Icc (c-10^(-25:ℤ)) (c+10^(-25:ℤ)), ∃ v, VariationalConclusion γ v :=",
              f"  conclusion_of_checked_range {root}",
              "#print axioms checked_assumption_1_5",
              "theorem checked_numerical_rate : FriendlyGraph.numericalRate :=",
              "  FriendlyGraph.numericalRate_of_variation checked_assumption_1_5",
              "#print axioms checked_numerical_rate", "end FriendlyGaussian"]
    (DEST / "CheckedAssumption.lean").write_text("\n\n".join(lines) + "\n")


def generate():
    tree = json.loads((ROOT / "partitions.json").read_text())["full"]
    rows = list(leaves(tree, Fraction(1, 1000), Fraction(49, 100)))
    if len(rows) != 440:
        raise ValueError("unexpected mesh size")
    DEST.mkdir(exist_ok=True)
    for start in range(0, len(rows), GROUP_SIZE):
        body = "\n".join(declaration(i, rows[i])
                         for i in range(start, min(start + GROUP_SIZE, len(rows))))
        (DEST / f"OuterGroup{start // GROUP_SIZE:03d}.lean").write_text(
            "import ReplayLeaf\nset_option maxHeartbeats 8000000\nnamespace FriendlyGaussian.Box\n\n" + body +
            "\nend FriendlyGaussian.Box\n")


    assembly(tree, (len(rows) + GROUP_SIZE - 1) // GROUP_SIZE)


if __name__ == "__main__":
    generate()
