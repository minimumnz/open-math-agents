"""Replay all inequalities in the certificate. Run without Python's -O flag."""
import argparse
from fractions import Fraction
from flint import ctx
import certify
from boundary import boundary
from center import center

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
    boxes = []
    tolerance = Fraction(-3, 10**7)
    certify.check(Fraction(1,1000),Fraction(49,100),certify.ball(tolerance),boxes)
    assert boxes[0][0] == Fraction(1,1000)
    assert boxes[-1][1] == Fraction(49,100)
    assert all(left[1] == right[0] for left,right in zip(boxes,boxes[1:]))
    print('Interior boxes:',len(boxes),'all upper endpoints below',tolerance)
    central.center()
    print('PASS at',ctx.prec,'bits')
