#!/usr/bin/env python3
"""Checks for Theorem 4, on the identity f(m,n+m)^2 = f(m,n)^2 + 1 (a question of K. Shultz).

  python3 check_shift.py [--seed 7] [--table DIR]

1. Algebra: the pair of columns that replaces a spread-out impurity, the inverted hub-star,
   and the growth factor of the Xiang-Yao recursion (sympy, exact).
2. Reduction lemma: for random nonnegative vectors y_1..y_N in R^k, at most k(k+3)/2 multiples
   u_j of them have the same second moments and no larger coordinate sums.
3. The whole reduction, run on matrices without any pure column: the rows stay orthogonal, no row gets
   shorter, the number of columns does not change, few mixed columns remain, and an identity block
   can be removed.
4. Failure of the identity for every m >= 3 (exact inequalities for m <= 200, matrices for m <= 40).
5. With --table DIR (folder Exploration/Local of github.com/tjligocki/Rupert, commit 7f0baee): where
   the identity fails among the cubes of that table (m <= 25, n <= 100).

Needs numpy, sympy and mpmath; about one minute.
"""
import argparse
import glob
import json
import os

import numpy as np
import sympy as sp
import mpmath as mp


def algebra():
    e1, e2 = sp.symbols("e1 e2", positive=True)
    k = e1 - e2
    rel = sp.expand(e1*(1-e1) + e2*(1-e2) - k)          # = 0 defines the pair
    # a = (1-e1, e1), b = (e2, 1-e2):  aa^T + bb^T = [[1-2k, k],[k, 1]]
    g11 = (1-e1)**2 + e2**2 - (1-2*k)
    g12 = e1*(1-e1) + e2*(1-e2) - k
    g22 = e1**2 + (1-e2)**2 - 1
    for g in (g11, g12, g22):
        assert sp.rem(sp.expand(g), rel, e1) == 0
    K = sp.symbols("K")
    E2 = ((1-K) - sp.sqrt((1-K)**2 - 2*K**2))/2
    assert sp.simplify(sp.expand((E2+K)*(1-E2-K) + E2*(1-E2) - K)) == 0
    assert sp.simplify(((1-K)**2 - 2*K**2).subs(K, sp.sqrt(2)-1)) == 0
    m, t = sp.symbols("m t")
    hub, leaf = 2*(m-1)*(1-t)**2, 2*m-3+2*t**2
    assert sp.expand(hub - leaf - (2*(m-2)*t**2 - 4*(m-1)*t + 1)) == 0
    x = sp.symbols("x")
    assert sp.factor(x*(3-x**2) - (1+x**2)) == sp.factor(-(x-1)*(x**2+2*x-1))
    assert sp.simplify((3-x**2)/(1+x**2) - (1+sp.sqrt(2))).subs(x, sp.sqrt(2)-1).simplify() == 0
    print("1. algebra: all identities hold")


def reduce_moments(y):
    """rows y_l >= 0 in R^k -> weights mu with few nonzeros, sum mu y y^T fixed, sum sqrt(mu) y not larger"""
    N, k = y.shape
    iu = np.triu_indices(k)
    K = k*(k+3)//2
    mu = np.ones(N)
    act = [l for l in range(N) if y[l].any()]
    mu[[l for l in range(N) if not y[l].any()]] = 0
    scale = y.max() if N else 1.0
    while len(act) > K:
        S = act[:K+1]
        Y = y[S]/scale
        A = np.vstack([(Y[:, iu[0]]*Y[:, iu[1]]).T, (Y/np.sqrt(mu[S])[:, None]).T])
        A = A/np.maximum(np.abs(A).max(axis=1, keepdims=True), 1e-300)
        nu = np.linalg.svd(A)[2][-1]
        nu = nu - np.linalg.lstsq(A, A @ nu, rcond=None)[0]   # one step of refinement
        if nu.min() >= 0:
            nu = -nu
        neg = nu < 0
        r = np.full(len(S), np.inf)
        r[neg] = mu[S][neg]/(-nu[neg])
        j = int(np.argmin(r))
        mu[S] = np.maximum(mu[S] + r[j]*nu, 0)
        mu[S[j]] = 0
        mu[mu < 1e-13] = 0                                    # rounding: such a weight counts as zero
        act = [l for l in act if mu[l] > 0]
    return mu


def lemma(rng, trials=400):
    worst = 0.0
    slack = 0.0
    for _ in range(trials):
        k = int(rng.integers(1, 8))
        N = int(rng.integers(1, 6*k*k+30))
        y = rng.random((N, k))
        kind = rng.integers(4)
        if kind == 1:
            y *= 10.0**(-rng.uniform(0, 4, (N, 1)))
        elif kind == 2:
            y *= rng.random((N, k)) < 0.4
        elif kind == 3:
            y = np.repeat(y[:1], N, axis=0)*(1+1e-3*rng.random((N, k)))
        mu = reduce_moments(y)
        assert (mu > 0).sum() <= k*(k+3)//2 and mu.min() >= 0
        Z = y.T @ y
        worst = max(worst, np.abs((y*mu[:, None]).T @ y - Z).max()/max(Z.max(), 1e-300))
        ex = (np.sqrt(mu) @ y - y.sum(0)).max()/max(y.sum(0).max(), 1e-300)
        slack = max(slack, ex)
    assert worst < 1e-8 and slack < 1e-8, (worst, slack)
    print(f"2. lemma: {trials} random families; second moments kept to {worst:.1e} (relative), "
          f"largest excess of a coordinate sum {slack:.1e}")


def reduce_matrix(X):
    """columns of X (m x N, l1-norm <= 1) -> mixed columns, integer multiplicities p of the unit vectors"""
    m = X.shape[0]
    cols = [X[:, l].copy() for l in range(X.shape[1])]
    p = np.zeros(m, dtype=int)
    k = 2*m-1
    K2 = k*(k+3)//2 + 4*(m-1)
    steps = 0
    while True:
        keep = []
        for c in cols:                                   # collect pure columns (up to rounding)
            i = int(np.argmax(np.abs(c)))
            if abs(c[i]) > 1-1e-11:
                p[i] += 1
            else:
                keep.append(c)
        cols = keep
        block = None
        for i in range(m):
            idx = [l for l, c in enumerate(cols) if int(np.argmax(np.abs(c))) == i]
            idx.sort(key=lambda l: 1-abs(cols[l][i]))
            if len(idx) >= K2+1 and sum(1-abs(cols[l][i]) for l in idx[:K2+1]) <= 0.4:
                block = (i, idx[:K2+1])
                break
        if block is None:
            return np.array(cols).T if cols else np.zeros((m, 0)), p, steps
        i, B = block
        others = [h for h in range(m) if h != i]
        dirs = [(h, s) for h in others for s in (1, -1)]
        y = np.zeros((len(B), k))
        for r, l in enumerate(B):
            c = cols[l]*np.sign(cols[l][i])
            for v, (h, s) in enumerate(dirs):
                y[r, v] = max(s*c[h], 0.0)
            y[r, -1] = max(1-np.abs(c).sum(), 0.0)
        mu = reduce_moments(y)
        u = np.sqrt(mu)[:, None]*y
        u = u[mu > 0]
        kap = y.sum(0)-u.sum(0)
        assert kap.min() > -1e-9
        kap = np.maximum(kap, 0)
        new = []
        for w in u:
            c = np.zeros(m)
            c[i] = 1-w.sum()
            for v, (h, s) in enumerate(dirs):
                c[h] += s*w[v]
            new.append(c)
        for v, (h, s) in enumerate(dirs):
            q = kap[v]
            e2 = ((1-q)-np.sqrt((1-q)**2-2*q*q))/2
            e1 = e2+q
            a = np.zeros(m); a[i] = 1-e1; a[h] = s*e1
            b = np.zeros(m); b[i] = e2; b[h] = s*(1-e2)
            new += [a, b]
            p[i] -= 1
            p[h] -= 1
        p[i] += len(B)-len(u)
        Bs = set(B)
        cols = [c for l, c in enumerate(cols) if l not in Bs]+new
        steps += 1


def whole(rng, cases=((2, 301, .002), (2, 700, .001), (3, 902, .001), (3, 1801, .0004), (4, 2203, .0004), (5, 4004, .0002))):
    for m, n, d in cases:
        X = np.zeros((m, n))
        X[np.arange(n) % m, np.arange(n)] = 1
        X += d*rng.standard_normal((m, n))/np.sqrt(m)
        w, V = np.linalg.eigh(X @ X.T)
        X = V @ np.diag(w**-0.5) @ V.T @ X              # orthonormal rows
        X /= np.abs(X).sum(0).max()                      # l1-norms <= 1
        lam = (X[0]**2).sum()
        pure0 = int((np.abs(X).max(0) == 1).sum())
        C, p, steps = reduce_matrix(X)
        G = C @ C.T + np.diag(p)
        off = np.abs(G-np.diag(np.diag(G))).max()
        assert off < 1e-7 and np.diag(G).min() > lam-1e-7
        assert C.shape[1]+p.sum() == n and p.min() >= 1
        assert np.abs(C).sum(0).max() <= 1+1e-9
        k = 2*m-1
        K2 = k*(k+3)//2+4*(m-1)
        tot = (1-np.abs(X).max(0)).sum()
        print(f"3. m={m} n={n}: lambda={lam:.4f}, pure columns {pure0}, impurity {tot:.3f} -> "
              f"{C.shape[1]} mixed columns after {steps} steps, multiplicities {p.tolist()}, "
              f"off-diagonal {off:.0e}, shortest row {np.diag(G).min():.6f}")
        if tot < m:
            assert C.shape[1] < 3.5*m*(K2+1)


def fails():
    mp.mp.dps = 60
    s = mp.sqrt(2)-1
    worst = None
    for m in range(3, 201):
        a, b = 2*(m-2), 4*(m-1)
        t = (b-mp.sqrt(b*b-4*a))/(2*a)
        assert t > mp.mpf(1)/(4*(m-1))
        up = s**(2*(m-1))                                # bound for f(m,m+1)^2 - 1
        assert 2*t*t > mp.mpf(1)/(8*(m-1)**2) > up
        worst = min(worst or 1e9, 2*t*t/up)
    tau = lambda L, x: (2*mp.sqrt(L)*x+(L-x*x)*mp.sqrt(L+x*x-1))/(L+x*x)

    def reaches(L, m):
        x = mp.mpf(0)
        for _ in range(m):
            x = tau(L, x)
            if x >= 1:
                return True
        return False
    vals = {}
    for m in range(1, 41):                               # Xiang-Yao value of f(m,m+1)^2
        lo, hi = mp.mpf(1), mp.mpf(2)
        for _ in range(190):
            c = (lo+hi)/2
            lo, hi = (lo, c) if reaches(c, m) else (c, hi)
        vals[m] = hi
        assert hi-1 <= s**(2*(m-1))*(1+mp.mpf(10)**-40)
    for m in range(3, 41):
        q = 2*m-3
        t = float((4*(m-1)-mp.sqrt(16*(m-1)**2-8*(m-2)))/(4*(m-2)))
        X = np.zeros((m, 2*(m-1)+(m-1)*q))
        for j in range(1, m):
            X[0, 2*j-2] = X[0, 2*j-1] = 1-t
            X[j, 2*j-2], X[j, 2*j-1] = t, -t
            X[j, 2*(m-1)+(j-1)*q:2*(m-1)+j*q] = 1
        assert X.shape[1] == q*m+1
        assert np.abs(X @ X.T-(q+2*t*t)*np.eye(m)).max() < 1e-10 and np.abs(np.abs(X).sum(0)-1).max() < 1e-12
    r = mp.findroot(lambda x: 4*x**4-28*x**3-7*x**2+16*x+16, mp.mpf("1.0149"))
    v = mp.findroot(lambda x: x**8+4*x**7-4*x**6-24*x**5+2*x**4+36*x**3-8*x**2-8*x+25, mp.mpf("1.4249"))
    assert abs(vals[3]-r) < mp.mpf(10)**-40
    print("4. identity fails for some n = qm+1, q <= 2m-4, for all 3 <= m <= 200; smallest ratio "
          f"{mp.nstr(worst, 5)}")
    print(f"   f(3,4)^2 + 1 = {mp.nstr(r+1, 15)},  f(3,7)^2 = {mp.nstr(v*v, 15)}")
    print("   f(m,m+1)^2 - 1, m=3..8:", [mp.nstr(vals[m]-1, 4) for m in range(3, 9)])


def table(d):
    lam = {}
    for f in glob.glob(os.path.join(d, "rupert_*", "cert_*.json")):
        m, n = map(int, os.path.basename(f)[5:-5].split("_"))
        lam[m, n] = 1/mp.mpf(json.load(open(f))["primal_verification"]["M_exact_str"])**2
    tot = strict = 0
    last = {}
    known = []
    for (m, n), v in sorted(lam.items()):
        if (m, n+m) in lam:
            tot += 1
            e = lam[m, n+m]-v-1
            assert e > -mp.mpf(10)**-20, (m, n, e)
            if e > mp.mpf(10)**-20:
                strict += 1
                last[m] = max(last.get(m, 0), n)
                r = n % m
                if r == 0 or m % (m-r) == 0:
                    known.append((m, n))
    print(f"5. table: {len(lam)} entries, {tot} pairs (n, n+m); strict inequality in {strict}")
    print("   largest n with strict inequality, and (2m-4)m+1:",
          {m: (last.get(m), (2*m-4)*m+1) for m in range(1, 9)})
    print("   strict although n = -d mod m with d | m:", known)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("--table")
    a = ap.parse_args()
    rng = np.random.default_rng(a.seed)
    algebra()
    lemma(rng)
    whole(rng)
    fails()
    if a.table:
        table(a.table)
    print("PASS")
