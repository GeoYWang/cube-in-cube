"""Four more entries for NumberDB T916 (largest m-cube in the unit n-cube), Dec 2026.

Every value is an algebraic number, given by an integer polynomial P with P(f) = 0 and a rational box
that contains exactly one real root of P. The script proves the isolation with a Sturm sequence in exact
rational arithmetic, refines the box by exact bisection until it fixes the requested number of
significant digits, and prints the value rounded to that many digits. Python standard library only,
so it runs unchanged in plain Python 3 and in SageMath.

Construction (lower bound) and optimality proof (upper bound) for each pair are in
https://github.com/GeoYWang/cube-in-cube ; the pointers are in ENTRIES below.

usage: python3 cube_edge_extra.py [digits]      (default 100)
"""
import sys
from fractions import Fraction as Fr

# Polynomials are coefficient lists, highest degree first.
ENTRIES = [
    # (3,5): f = 2*sqrt(2) - sqrt(3); (sqrt8 - sqrt3)^2 = 11 - 2*sqrt24, so f^4 - 22 f^2 + 25 = 0.
    #   construction: README "Lower bounds", REPORT.md §4, Lean theorem cubeFits_3_5;
    #   optimality:   REPORT.md §5, logs/verify35_w*.log (and the faster v2 re-run, REPORT.md §12.1).
    (3, 5, "2*sqrt(2) - sqrt(3)", [1, 0, -22, 0, 25], (Fr(1096, 1000), Fr(1097, 1000))),
    # (3,7): root of f^8+4f^7-4f^6-24f^5+2f^4+36f^3-8f^2-8f+25 (irreducible).
    #   construction: REPORT.md §9.1, code/opt_defs.py, logs/lower_exact_general.log;
    #   optimality:   REPORT.md §11, logs/general/verify37_exact.log, cover37_exact.log.
    (3, 7, "root of x^8+4x^7-4x^6-24x^5+2x^4+36x^3-8x^2-8x+25 near 1.4249",
     [1, 4, -4, -24, 2, 36, -8, -8, 25], (Fr(14248, 10000), Fr(14249, 10000))),
    # (4,5): root of a degree-28 even polynomial (irreducible), Hervay's staircase value.
    #   construction: REPORT.md §9.1/§9.6, code/lower_exact_45.py (Krawczyk), logs/lower_exact_45.log;
    #   optimality:   REPORT.md §12.3, logs/general/verify45_exact.log, cover45_exact.log.
    (4, 5, "root of the degree-28 polynomial below near 1.000839",
     [16384, 0, -311296, 0, 1953792, 0, -5911552, 0, 9990656, 0, -9787648, 0, 5277456, 0,
      -1401760, 0, 560248, 0, -705736, 0, 375249, 0, -50488, 0, 6296, 0, -21600, 0, 10000],
     (Fr(10008394, 10000000), Fr(10008395, 10000000))),
    # (4,6): f = 3*sqrt(2)/4, root of 8 f^2 - 9.
    #   construction: REPORT.md §9.1 (two copies of the optimal square for f(2,3));
    #   optimality:   REPORT.md §12.1-§12.2, logs/general/verify46_exact.log, cover46.log.
    (4, 6, "3*sqrt(2)/4", [8, 0, -9], (Fr(106, 100), Fr(107, 100))),
]


def peval(p, t):
    v = Fr(0)
    for c in p:
        v = v * t + c
    return v


def pderiv(p):
    n = len(p) - 1
    return [c * (n - i) for i, c in enumerate(p[:-1])]


def prem(a, b):
    """Remainder of a by b (Fractions)."""
    a = [Fr(c) for c in a]
    while len(a) >= len(b) and any(a):
        q = a[0] / b[0]
        for i in range(len(b)):
            a[i] -= q * b[i]
        a.pop(0)
    while a and a[0] == 0:
        a.pop(0)
    return a


def sturm(p):
    seq = [[Fr(c) for c in p], [Fr(c) for c in pderiv(p)]]
    while True:
        r = prem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])
    return seq


def sign_changes(seq, t):
    vals = [peval(s, t) for s in seq]
    vals = [v for v in vals if v != 0]
    return sum(1 for a, b in zip(vals, vals[1:]) if (a > 0) != (b > 0))


def roots_in(p, lo, hi):
    seq = sturm(p)
    return sign_changes(seq, lo) - sign_changes(seq, hi)


def refine(p, lo, hi, width):
    slo = peval(p, lo) > 0
    while hi - lo > width:
        mid = (lo + hi) / 2
        v = peval(p, mid)
        if v == 0:
            return mid, mid
        if (v > 0) == slo:
            lo = mid
        else:
            hi = mid
    return lo, hi


def round_sig(q, digits):
    """Decimal string of the rational q > 0 rounded half-up to `digits` significant digits."""
    e = 0
    while q >= 10 ** (e + 1):
        e += 1
    while q < 10 ** e:
        e -= 1
    k = q * Fr(10) ** (digits - 1 - e)
    n = int(k)
    if k - n >= Fr(1, 2):
        n += 1
    s = str(n)
    point = e + 1
    return s[:point] + "." + s[point:] if point > 0 else "0." + "0" * (-point) + s


def main():
    digits = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    for m, n, form, p, (lo, hi) in ENTRIES:
        assert peval(p, lo) != 0 and peval(p, hi) != 0
        k = roots_in(p, lo, hi)
        assert k == 1, (m, n, k)
        a, b = refine(p, lo, hi, Fr(1, 10 ** (digits + 8)))
        sa, sb = round_sig(a, digits), round_sig(b, digits)
        status = "same rounding at both ends" if sa == sb else "ends round differently: value within 1 unit of the last place"
        print(f"f({m},{n}) = {form}")
        print(f"  polynomial (degree {len(p) - 1}): {p}")
        print(f"  isolating box [{lo}, {hi}]: exactly 1 root (Sturm)")
        print(f"  {sa}")
        print(f"  ({status})")


if __name__ == "__main__":
    main()
