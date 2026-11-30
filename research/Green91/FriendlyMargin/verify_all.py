"""Replay all inequalities in the certificate. Run without Python's -O flag."""
import argparse
import json
from pathlib import Path
from fractions import Fraction
from flint import ctx
import certify
from boundary import boundary
from center import center

def verify_partition(node, lower, upper, reduced):
    if "split" in node:
        midpoint = (lower + upper) / 2
        children = node["split"]
        return (verify_partition(children["left"], lower, midpoint, reduced)
                + verify_partition(children["right"], midpoint, upper, reduced))
    box = node["box"]
    assert all(type(box[k]) is int and 0 <= box[k] <= 8192 for k in ("a", "b"))
    x, y = (Fraction(-box[k], 8192) for k in ("a", "b"))
    bound = 2 * certify.arb(2).log() + 2 * certify.H(certify.ball(upper))
    bound += certify.tangent_at(1 - lower, 1 - upper, y)
    if not reduced:
        bound += certify.tangent_at(upper, lower, x)
    assert bound < certify.ball(Fraction(-3, 10**7)), (lower, upper, x, y, bound)
    return 1

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("The verifier requires Python assertions.")
    parser = argparse.ArgumentParser()
    parser.add_argument('--bits', type=int, default=100)
    args = parser.parse_args()
    if args.bits < 100:
        raise SystemExit("Use at least 100 bits.")
    # Modules construct pi, gamma and interval constants at import time.
    # For a precision replay, reconstruct every such constant.
    import importlib
    import center as central
    import boundary as edges
    ctx.prec = args.bits
    certify.reset_precision(args.bits)
    importlib.reload(central)
    importlib.reload(edges)
    edges.boundary()
    data = json.loads(Path(__file__).with_name("partitions.json").read_text())
    small = verify_partition(data["reduced"], Fraction(1,10**6), Fraction(1,1000), True)
    full = verify_partition(data["full"], Fraction(1,1000), Fraction(49,100), False)
    assert (small, full) == (6, 440)
    print("Fixed partition replay:", small, "reduced and", full, "full interval bounds")
    central.center()
    print('PASS at',ctx.prec,'bits')
