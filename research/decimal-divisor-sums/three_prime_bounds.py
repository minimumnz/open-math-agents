"""Certify bounds on the next prime, uniformly over all remaining factors."""

from itertools import product

from flint import fmpz

from three_prime_windows import compatible, intervals, reflected, upper
from two_primes import exponent_cutoff


def find_depth(ps):
    dec = next(p for p in ps if p in (2, 5))
    for h in range(1, 12):
        caps = [exponent_cutoff(min(p, 10 // p) if p == dec else p, 10**h) for p in ps]
        for es in product(*[list(range(1, E)) + [-1] for E in caps]):
            data = tuple(zip(ps, es))
            if upper(h, data) and reflected(dec, h, data) and compatible(ps, es, h):
                break
        else:
            for es in product(*[list(range(1, E)) + [-1] for E in caps]):
                data = tuple(zip(ps, es))
                if upper(h, data) != any(intervals(ps, es, h, False)[1]) or reflected(
                    dec, h, data
                ) != any(intervals(ps, es, h, True)[1]):
                    raise ValueError(("interval evaluators disagree", ps, es, h))
                if compatible(ps, es, h):
                    raise ValueError((ps, es, h))
            return h
    raise ValueError(ps)


if __name__ == "__main__":
    for p in [2, 5]:
        for q in [1] + [
            q for q in range(3, 100) if q not in (2, 5) and fmpz(q).is_prime()
        ]:
            print(p, q, find_depth((p,) if q == 1 else (p, q)), flush=True)
