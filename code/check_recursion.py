"""Compare Theorem 1 and the recursive construction (Theorem 5) with Ligocki's table of cubes.

    python check_recursion.py PATH_TO/Rupert/Exploration/Local [cube_21_53.csv]

The first argument is the folder with the rupert_MMM_NNN/cert_MMM_NNN.json files of
https://github.com/tjligocki/Rupert (commit 7f0baee).  Writes improved_lower_bounds.csv.
Needs numpy and mpmath.
"""
import csv
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 80
MMAX, NMAX = 25, 100


def table(folder):
    out = {}
    for f in sorted(Path(folder).glob("rupert_*/cert_*.json")):
        m, n = (int(z) for z in f.stem.split("_")[1:])
        if m <= MMAX and n <= NMAX:
            out[m, n] = 1 / mp.mpf(json.loads(f.read_text())["primal_verification"]["M_exact_str"]) ** 2
    return out


def theorem1(m, n):
    """f(m,n)^2 if n = -d mod m for a divisor d of m, else None."""
    if n % m == 0:
        return mp.mpf(n // m)
    d = m - n % m
    if m % d:
        return None
    p = m // d
    return n // m + mp.mpf(p - 1) / (mp.sqrt(p) + mp.sqrt(2)) ** 2


def theta_j(j, g):
    """lambda_j(g) - 1: smallest th > 0 for which the j-fold iterate maps sqrt(th/g) to 1."""
    def excess(u):
        th = mp.e ** u
        lam, x = 1 + th, mp.sqrt(th / g)
        for _ in range(j):
            if x > 1:
                return mp.mpf(1)
            x = (2 * mp.sqrt(lam) * x + (lam - x * x) * mp.sqrt(th + x * x)) / (lam + x * x)
        return x - 1
    a = mp.mpf(-70)
    while excess(a + mp.mpf("0.25")) < 0:
        a += mp.mpf("0.25")
    b = a + mp.mpf("0.25")
    for _ in range(40):
        c = (a + b) / 2
        a, b = (c, b) if excess(c) < 0 else (a, c)
    return mp.e ** mp.findroot(excess, (a, b), solver="secant", tol=mp.mpf(10) ** -140, verify=False)


def main():
    tab = table(sys.argv[1])
    print("table entries:", len(tab))

    bad = [k for k in tab if theorem1(*k) is not None and abs(tab[k] - theorem1(*k)) > mp.mpf(10) ** -9]
    print("entries covered by Theorem 1:", sum(theorem1(*k) is not None for k in tab), " disagreements:", bad)

    agree, smaller, larger, worst = 0, [], [], mp.mpf(0)
    for M in range(2, MMAX + 1):
        for N in range(M + 1, 2 * M):
            p = N - M
            j = -(-M // p) - 1
            g = theorem1(M - j * p, p)
            if g is None:
                continue
            th = theta_j(j, g)
            e = (tab[M, N] - 1 - th) / th
            if abs(e) < mp.mpf(10) ** -9:
                agree += 1
                worst = max(worst, abs(e))
            else:
                (smaller if e < 0 else larger).append((M, N))
    print(f"recursion with g from Theorem 1: {agree + len(smaller) + len(larger)} pairs, {agree} agree "
          f"(largest relative difference of f^2-1: {mp.nstr(worst, 2)}), table smaller: {smaller}, larger: {larger}")

    # close the table under direct sums, f(m,n+m)^2 >= f(m,n)^2+1 and the recursion
    old = {k: float(v) for k, v in tab.items()}
    F = np.zeros((MMAX + 1, NMAX + 1))
    how = {}
    for (m, n), v in old.items():
        F[m, n] = v
    if len(sys.argv) > 2:
        X = np.loadtxt(sys.argv[2], delimiter=",")
        G = X @ X.T
        lam = G[0, 0] / np.abs(X).sum(0).max() ** 2
        print("cube_21_53.csv: size", X.shape, " max |XX^T - lam I| = %.1e" % np.abs(G - G[0, 0] * np.eye(len(X))).max(),
              " f(21,53)^2 >= %.10f" % lam, " table %.10f" % old[21, 53], " f(23,58)^2 table %.10f" % old[23, 58])
        if lam > F[21, 53]:
            F[21, 53], how[21, 53] = lam, "local search"
    memo = {}
    changed = True
    while changed:
        changed = False
        for m in range(1, MMAX + 1):
            for n in range(m + 1, NMAX + 1):
                best, why = F[m, n], None
                if n >= 2 * m and F[m, n - m] + 1 > best + 1e-12:
                    best, why = F[m, n - m] + 1, f"identity block + ({m},{n - m})"
                if n < 2 * m:
                    p = n - m
                    j = -(-m // p) - 1
                    key = j, round(F[m - j * p, p], 14)
                    if key not in memo:
                        memo[key] = float(1 + theta_j(j, mp.mpf(F[m - j * p, p])))
                    if memo[key] > best + 1e-12:
                        best, why = memo[key], f"recursion j={j} from ({m - j * p},{p})"
                for a in range(1, m // 2 + 1):
                    for b in range(a, n - m + a + 1):
                        w = min(F[a, b], F[m - a, n - b])
                        if w > best + 1e-12:
                            best, why = w, f"({a},{b}) + ({m - a},{n - b})"
                if why:
                    F[m, n], how[m, n], changed = best, why, True
    rows = [(m, n, old[m, n], F[m, n], how[m, n]) for (m, n) in sorted(how) if F[m, n] > old[m, n] + 1e-9]
    with open("improved_lower_bounds.csv", "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["m", "n", "f2_table", "f2_improved", "construction"])
        w.writerows([m, n, "%.12f" % a, "%.12f" % b, c] for m, n, a, b, c in rows)
    print("improved entries:", len(rows))

    top, viol = 0.0, []
    groups = {}
    for (m, n) in old:
        groups.setdefault(Fraction(n, m), []).append(F[m, n])
    for r in sorted(groups):
        if min(groups[r]) < top - 1e-9:
            viol.append(str(r))
        top = max(top, max(groups[r]))
    print("ratios n/m at which the best known value decreases:", viol if viol else "none")


if __name__ == "__main__":
    main()
