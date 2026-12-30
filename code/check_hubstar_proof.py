"""Numerical test of the proof of Proposition 4.1 (hub-star bound).

Random lambda-matrices (pairwise orthogonal rows of squared length lambda, columns of l1-norm <= 1) are
built from explicit cubes by direct sums, a random rotation of the columns and rescaling.  The script then
runs the proof on them: it eliminates heavy rows as in Lemma 4.3, and checks every inequality of
Lemmas 4.2-4.5 and the final count.  Needs numpy only.

    python check_hubstar_proof.py [seconds] [seed]
"""
import math
import sys
import time

import numpy as np

S0 = 0.231802934506158          # root of 32 s^3 - 64 s^2 + 39 s - 6
TOL = 1e-9


def l1(X):
    return np.abs(X).sum(0)


def hub_star(p, q):
    """The optimal cube of Theorem 1 for (p, (q+1)p-1)."""
    s = 1 / (2 + math.sqrt(2 * p))
    X = np.zeros((p, 2 * p - 1))
    X[0, 0] = 1
    for i in range(1, p):
        X[i, 2 * i - 1] = X[i, 2 * i] = 1 - s
        X[0, 2 * i - 1], X[0, 2 * i] = s, -s
    return np.hstack([X] + [np.eye(p)] * (q - 1))


def direct_sum(blocks):
    M, N = sum(b.shape[0] for b in blocks), sum(b.shape[1] for b in blocks)
    X = np.zeros((M, N))
    i = j = 0
    for b in blocks:
        X[i:i + b.shape[0], j:j + b.shape[1]] = b
        i += b.shape[0]
        j += b.shape[1]
    return X


def random_rotation(N, eps, rng):
    A = rng.standard_normal((N, N)) * (rng.random((N, N)) < rng.choice([.05, .2, 1.0]))
    A = (A - A.T) / 2
    A *= eps / max(1e-9, np.abs(A).max())
    return np.linalg.solve(np.eye(N) + A / 2, np.eye(N) - A / 2)


def run_proof(X, q, s, rng):
    """Run the proof for a (q+theta)-matrix X and check every step.  Returns the number of eliminations."""
    M0, N0 = X.shape
    t, th = 1 - s, 1 - 4 * s + 2 * s * s
    lam, al = q + th, (1 - 2 * s) ** 2
    be, e = q * al + th, (1 - math.sqrt(th)) / 2
    c1, c2 = 2 * s / t, 2 * t / (1 + t)
    omega = lambda y: c1 * y + (c2 - c1) * np.maximum(y - t * t, 0)
    assert e <= al + 1e-12
    assert np.abs(X @ X.T - lam * np.eye(M0)).max() < 1e-8 and l1(X).max() <= 1 + 1e-10
    X, unit, cap, steps = X.copy(), np.ones(N0, bool), np.ones(N0), 0
    while X.shape[0]:
        found = None
        for i in rng.permutation(X.shape[0]):
            big = np.where(unit & (np.abs(X[i]) >= t))[0]
            if len(big) == q and (X[i, big] ** 2).sum() >= q - 1 + t * t:
                rest = [k for k in np.where(unit)[0] if abs(X[i, k]) >= e and k not in set(big)]
                if rest:
                    found = (i, big, rng.choice(rest))
                    break
        if found is None:
            break
        i, B, k = found
        sign = np.ones(X.shape[1])
        sign[[l for l in [*B, k] if X[i, l] < 0]] = -1
        Y = X * sign
        a, b = Y[i, B], 1 - Y[i, B]
        D, h = (a * b).sum(), math.sqrt(lam - (a ** 2).sum())
        assert (b ** 2).sum() + (D / h) ** 2 <= 2 * s * s + TOL and (1 - h + D / h) / 2 <= e + TOL     # Lemma 4.2
        R = np.delete(Y, i, 0)
        p = R[:, B] @ a
        v = (R[:, k] - p / h) / (h + Y[i, k])
        keep = [l for l in range(X.shape[1]) if l != k and l not in set(B)]
        new1 = R[:, keep] - np.outer(v, Y[i, keep])
        cc = 1 / (h * (h + math.sqrt(lam)))
        new2, gam = R[:, B] + cc * np.outer(p, a), b + cc * a * D
        assert (l1(new1) <= cap[keep] + TOL).all() and (l1(new2) <= gam + TOL).all()                    # Lemma 4.3
        assert (gam ** 2).sum() <= 2 * s * s + TOL
        X = np.hstack([new1, new2])
        unit = np.concatenate([unit[keep], np.zeros(q, bool)])
        cap = np.concatenate([cap[keep], gam])
        steps += 1
        if X.shape[0]:
            assert np.abs(X @ X.T - lam * np.eye(X.shape[0])).max() < 1e-7
    M, U = X.shape[0], int(unit.sum())
    if M:                                                                                              # counting
        T = [np.where(unit & (np.abs(X[i]) >= t))[0] for i in range(M)]
        heavy = [len(T[i]) == q and (X[i, T[i]] ** 2).sum() >= q - 1 + t * t for i in range(M)]
        light = [i for i in range(M) if not heavy[i]]
        for i in light:
            assert omega(X[i, unit] ** 2).sum() <= 4 * s * t * q + TOL                                  # Lemma 4.4
        covered = set(l for i in range(M) if heavy[i] for l in T[i])
        for l in np.where(unit)[0]:
            if l not in covered:
                assert (X[:, l] ** 2).sum() <= al + omega(X[light, l] ** 2).sum() + TOL                 # Lemma 4.5
    assert be * M <= al * U + (cap[~unit] ** 2).sum() + 1e-8                                            # (6)
    assert be * M0 <= al * N0 + 1e-8
    return steps


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 30
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
    count = eliminations = 0
    by_q = {}
    start = time.time()
    while time.time() - start < seconds:
        q0 = int(rng.integers(1, 6))
        blocks = [hub_star(int(rng.integers(1, 8)), q0) for _ in range(rng.integers(1, 5))]
        blocks += [np.hstack([np.eye(1)] * (q0 + 1))] * int(rng.integers(0, 3))
        low = min((b[0] ** 2).sum() for b in blocks)
        X = direct_sum([b * math.sqrt(low / (b[0] ** 2).sum()) for b in blocks])
        X = X @ random_rotation(X.shape[1], rng.choice([1e-6, .01, .05, .1, .3, .6]), rng)
        X /= l1(X).max()
        lam = (X[0] ** 2).sum()
        # choose q and s with q + theta(s) <= lam
        smin_theta = 1 - 4 * S0 + 2 * S0 ** 2
        q = int(math.floor(lam - smin_theta))
        if q < 1:
            continue
        top = min(lam - q, 1 - 1e-9)
        s = rng.uniform(1 - math.sqrt((1 + top) / 2) + 1e-12, S0)
        eliminations += run_proof(X * math.sqrt((q + 1 - 4 * s + 2 * s * s) / lam), q, s, rng)
        count += 1
        by_q[q] = by_q.get(q, 0) + 1
    print(f"matrices checked: {count}, row eliminations: {eliminations}, by q: {dict(sorted(by_q.items()))}")
    print("all inequalities of Lemmas 4.2-4.5 and the bound (6) held")


if __name__ == "__main__":
    main()
