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
            "import ReplayLeaf\nnamespace FriendlyGaussian.Box\n\n" + body +
            "\nend FriendlyGaussian.Box\n")


if __name__ == "__main__":
    generate()
