# Largest m-cube in an n-cube: f(3,5) = 2√2 − √3

Date: 2026-12-22 (§§1–8); later rounds are dated in their headings. The results of §§1–12 are published in
https://doi.org/10.5281/zenodo.25799405. **§13 (31 December 2026) is newer and settles f(4,7), which §§6, 9 and 12 treat
as open.**

## 1. Result

**Theorem (computer-assisted).** The largest edge of a 3-dimensional cube contained in the unit 5-cube is

    f(3,5) = 2√2 − √3 = 1.0963763171773128040759311069…

Status of rigour:
- lower bound f(3,5) ≥ 2√2 − √3: explicit cube, checked exactly with sympy (`code/lower_exact.py`, `logs/lower_exact.log`);
- upper bound: a local lemma checked with mpmath interval arithmetic (`code/local_lemma_verify.py`) plus a branch-and-bound
  whose ~324,000 leaves were each re-checked with exact rational weak-duality certificates (`code/verify.py`, `logs/verify35_w*.log`: PASS, 0 failures).
- Not formalised in Lean. The checkers are our own Python (≈300 lines).

## 2. Status before this work (checked 2026-12-22)

f(m,n) is listed in Croft–Falconer–Guy, *Unsolved Problems in Geometry* (1991); MathWorld "Cube Square Inscribing" (2004).
Known exact values: f(1,n) = √n; f(m,n) = √(n/m) when m | n; f(2,n) = √((4n−3)/8) for odd n; f(3,4) = 1.00743… (root of
4x⁴−28x³−7x²+16x+16, DeVicci/Shultz, KITP preprint 13-142; also Huber–Shultz–Wetzel, Amer. Math. Monthly 2018).
The numberdb collection (github.com/numberdb/numberdb-data issue #491, 2026-12-02) lists exactly these as the proven
cases and says the other pairs have no proved optimum. Web searches found no value for f(3,5).

## 3. Reformulation (exact)

An m-cube with centre c, edge s and orthonormal edge directions u_1..u_m (columns of an n×m matrix U, UᵀU = I) lies in
[0,1]^n iff s·Σ_i |U_ji| ≤ 2 min(c_j, 1−c_j) for every j; c_j = 1/2 is optimal. Hence

    f(m,n) = 1/g(m,n),   g(m,n) = min_{UᵀU = I} max_j ‖row_j(U)‖₁ .

For (3,5): g* = (2√2 + √3)/5 = 0.9120955864630135…, and 1/g* = 2√2 − √3.

## 4. Lower bound: the optimal cube

With a = (2√3 − √2)/10 and b = 1/√2 + a,

    U = [ 0     −1/√2   a ]
        [ 1/√2   0      a ]
        [ 0     −1/√2  −a ]
        [ 0      0      b ]
        [ 1/√2   0     −a ]

UᵀU = I exactly and every row has ℓ1-norm g*. (a solves 5a² + √2 a − 1/2 = 0, which equalises row 4 with the others.)
The numerical search (`code/numeric.py`, 1000 random starts, SLSQP on the epigraph) finds this value from 48% of starts and
nothing better. The same code reproduces f(2,3) = 3√2/4, f(3,4) = 1.0074347568842 and f(2,5) = √(17/8).

## 5. Upper bound

**Canonical form.** Signed permutations of rows and of columns preserve g, so we may assume
U₁₁ = max|U_ji|, U₂₁ ≥ U₃₁ ≥ U₄₁ ≥ U₅₁ ≥ 0, U₁₂ ≥ U₁₃ ≥ 0. Then U₁₁ ≥ 1/√5 > 7/16. Root box: U₁₁ ∈ [7/16, 1],
column-1 and row-1 entries in [0,1], others in [−1,1]; split into 64 root boxes.

**Local lemma** (`code/local_radius.py`, rigorous check `code/local_lemma_verify.py`, `logs/local_lemma_verify.log`).
Let W be the matrix above. For every U and D = U − W:
‖row_j(U)‖₁ ≥ Σ_{W_ji≠0} sign(W_ji)U_ji + Σ_{W_ji=0}|U_ji| = g* + φ_j(D), since each row of W has ℓ1-norm g*.
If U is orthonormal, sym(WᵀD) = −DᵀD/2, so |sym(WᵀD)_pq| ≤ (5/2)‖D‖²_max. By homogeneity it suffices that on each of
the 30 facets E_k = ±1 of the unit max-ball, min{max_j φ_j(E) : |E| ≤ 1, |sym(WᵀE)_pq| ≤ (5/2)R} ≥ 0.
For R = 0.0492 all 30 facet LPs have interval-certified lower bound ≥ 1.0×10⁻⁴ > 0. Conclusion: every orthonormal U with
‖U − W‖_max ≤ 0.0492 has g(U) ≥ g*. By symmetry the same holds around each of the 24 canonical images of W; the
branch-and-bound uses radius 0.044.

**Branch-and-bound** (`code/bb.py`). On a box B: LP relaxation with variables U ∈ B, z ≥ |U|, w_jpq ≈ U_jp U_jq
(McCormick envelopes, tangent cuts for squares), slacks s_pq ≥ 0 on |Σ_j w_jpq − δ_pq| ≤ s_pq, objective t + 10 Σ s,
constraints Σ_i z_ji ≤ t plus the canonical inequalities. Every orthonormal U ∈ B gives a feasible point with s = 0 and
objective = its max row ℓ1-norm, so LP value ≥ g* rules out B. Boxes are also discarded if the canonical linear
inequalities are infeasible on B, or if B lies in a local-lemma ball. Otherwise bisect the widest coordinate.

Run (4 workers, `logs/main35_w*.log`): 647,566 LPs, ~11.5 minutes wall time. Leaves: 323,519 LP, 208 linear-infeasible,
384 local-lemma. No box was left unresolved; the smallest box ever split had width 0.0625.

**Exact re-check** (`code/verify.py`). Replays the bisection tree from the root boxes with the same split rule (so the leaves
cover the domain; every stored leaf was reached), rebuilds every LP row in exact rationals from the box, rounds the stored
dual vector to rationals (clipped at 0) and evaluates the weak-duality bound min_box (c + Aᵀy)ᵀx − yᵀb exactly. It must be
≥ G = 0.91209558646302 (> g*, checked with 60-digit interval arithmetic). Result: all 323,519 LP leaves pass (smallest
margin in a 300-leaf sample: 7×10⁻⁵), all linear-infeasible and local leaves pass. Sanity checks: with zero dual vectors no
leaf passes; with threshold 0.95 about a third fail.

The raw leaf files (`runs/main35_w*.pkl`, 600 MB) are not kept in the project folder; `bb.py` regenerates them in ~12 minutes.

## 6. Other values (numerical only, not proved)

| (m,n) | best value found | closed form (guess) |
|---|---|---|
| (4,5) | 1.0008394468593 | equals the staircase / ν(5) value from `rupert/hypercube` |
| (4,6) | 1.0606601717798 | 3√2/4 = f(2,3) |
| (5,6) | 1.0000934735765 | staircase ν(6) |
| (3,7) | 1.4248776678703 | ? |
| (4,7) | 1.1213203435596 | 3/√2 − 1 |
| (5,7) | 1.0121020898801 | ? |
| (6,7) | 1.0000103888374 | staircase ν(7) |

Logs: `logs/numeric_m*_n*.json` (1000 starts each).

## 7. What did not work

- Lasserre level-2 moment relaxation (`code/lasserre.py`): the bound is below 0.80, far from g* = 0.912.

## 8. Files

`code/numeric.py`, `code/lower_exact.py`, `code/sharpness.py`, `code/local_radius.py`, `code/local_lemma_verify.py`,
`code/bb.py`, `code/verify.py`, `code/bb35.py` (first, unlogged version), `logs/`.

---

## 9. Further pairs (m,n) — worker report, 2026-12-22 (17:10–20:50 UTC)

All new code is in new files; `bb.py`, `bb35.py`, `local_*.py` for (3,5) are unchanged. `verify.py` received one small fix (§9.6).
New files: `code/opt_defs.py` (exact optima), `code/lower_exact_general.py`, `code/lower_exact_45.py`, `code/images.py`
(canonical images of any W), `code/local_general.py`, `code/local_general2.py` (local lemma, any (m,n)), `code/bb_rlt.py`
(stronger LP), `code/bb_general.py` (B&B, any (m,n)), `code/queue_run.sh` (dynamic root queue), `code/verify_general.py`
(exact re-check, integer arithmetic), `code/knuth_estimate.py` (tree-size estimates). Logs in `logs/general/` and `logs/`.

### 9.1 Exact optima (lower bounds, rigorous)

| (m,n) | f (conjectured = proved lower bound) | g* = 1/f | check |
|---|---|---|---|
| (4,6) | 3√2/4 = 1.0606601717798… (= f(2,3)) | 2√2/3 | sympy exact, `logs/lower_exact_general.log` |
| (4,7) | 3/√2 − 1 = 1.1213203435596… | (3√2+2)/7 | sympy exact |
| (3,7) | 1.4248776678703154574… , root of f⁸+4f⁷−4f⁶−24f⁵+2f⁴+36f³−8f²−8f+25 | root of 25y⁸−8y⁷−8y⁶+36y⁵+2y⁴−24y³−4y²+4y+1 (irreducible) | exact reduction mod the polynomial + isolating interval |
| (4,5) | 1.00083944685934978860… , root of a degree-28 irreducible even polynomial (see log) | | Krawczyk interval-Newton existence proof, `logs/lower_exact_45.log` |

Structures (all rows of the optimal U have ℓ1-norm g*, so U is "fully active"):
- (4,6): block diagonal, two copies of the optimal 3×2 matrix for f(2,3) (rows {1,3,6}×cols {1,4}, rows {2,4,5}×cols {2,3}).
  So f(4,6) ≥ f(2,3) for a trivial reason; numerically nothing better exists (97% of 1000 starts reach it).
- (4,7): one column (g*, ±b, …, ±b), b = (4−√2)/14, and three columns ±1/√2 on disjoint row pairs.
- (3,7): U = [[−x,z,−p],[y,0,0],[x,z,−p],[0,w,q],[0,−y,0],[0,−y,0],[y,0,0]] with y = g*; x,z,w,p,q are explicit
  polynomials in y (shape-position Groebner basis, in `opt_defs.py`). 6 equations, 6 unknowns.
- (4,5): the Hervay staircase pose; 9 equations in 9 unknowns (`lower_exact_45.py`).

Sharpness: for all four optima the floating LP "descent cone" test gives cone extent 0 (no first-order descent direction).
The rigorous substitute is the local lemma below.

### 9.2 Local lemmas (rigorous, interval weak duality)

`local_general.py` (as for (3,5)) and `local_general2.py` (sharper orthonormality rows: (WᵀE)_pp ∈ [−(R/2)Σ_j z_jp, 0],
|sym(WᵀE)_pq| ≤ (R/4)Σ_j(z_jp+z_jq)). Every orthonormal U with ‖U−W‖_max ≤ R has g(U) ≥ g*:

| (m,n) | R (v1) | R (v2) | logs |
|---|---|---|---|
| (4,6) | 0.045 | 0.085 | `logs/local_general_verify.log`, `logs/local_general2_verify.log` |
| (4,7) | 0.030 | 0.045 | |
| (3,7) | 0.0065 | 0.0095 | |
| (4,5) | 0.0009 | 0.0009 | |
(For (3,5) v2 gives R ≈ 0.065 numerically, vs 0.0492 before.)

### 9.3 Branch-and-bound: generic code and a stronger relaxation

`bb_general.py` = the (3,5) scheme for any (m,n) (root U11 ≥ lo0 with lo0²·n ≤ 1, 64 root boxes, local balls around
all canonical images of W from `images.py`: 224 images for (3,7), 576 for (4,6), 720 for (4,7)), plus two options:
- `RELAX=rlt` (`bb_rlt.py`): rows that use the target T as a constant, valid for every U in the box with g(U) ≤ T:
  Σ_i U_ji² ≤ 1 (row norms); a ≥ |w| for the off-diagonal products; the RLT row (T − Σ_i|U_ji|)|U_jp| ≥ 0, i.e.
  w_jpp + Σ_{q≠p} a_j,pq ≤ T z_jp; the chord of |x| as an upper bound for z. (R1, R3 carry a penalised elastic slack.)
  If the LP value is ≥ T, no U in the box has g(U) < T.
- `SPLIT=gap`: split the coordinate maximising width × (McCormick gap at the LP solution); split indices are logged in
  DFS order and replayed by the verifier.
On (3,5), 5 root boxes at g*: plain 30,741 LPs / 120 s; rlt 11,117 / 48 s; rlt+gap 8,073 / 37 s
(`logs/general/relax_comparison_35.log`). LP time ≈ 5–7 ms (N = 21–28 entries).

`verify_general.py`: replays the tree (leaves must cover each root box; leftover leaves / splits = failure), rebuilds
every LP row from the box, rounds the stored dual down to a multiple of 2⁻⁶⁰ and evaluates the weak-duality bound in
exact integer arithmetic (all data are dyadic; Fraction fallback). Local leaves are checked against interval enclosures
of the exact images. Sanity checks on a (3,5) file: removing one leaf → FAIL at once; zero duals → every LP leaf fails;
claimed target 0.95 → 2,560 of 3,986 leaves fail.

### 9.4 Cost estimates (why (4,6) and (4,7) were not attempted in full)

Knuth random-dive estimates of the tree size (number of nodes, `code/knuth_estimate.py`, `logs/general/knuth_estimates.log`;
these estimators are heavy-tailed; for (3,5) at g* they gave 1.6e5–6.3e5 against 6.5e5 real, for (3,7) at 0.685 and 0.697 they matched the real runs to within ~30%):

| (m,n) | target | est. nodes | comment |
|---|---|---|---|
| (3,5) | g*, local 0.044 | 1.6e5–6.3e5 | true run: 6.5e5 LPs |
| (4,6) | 0.85 / 0.88 / 0.91 / g* | 3.2e6 / 7.1e6 / 2.0e7 / 2.0e7–6.7e7 | trivial bound g ≥ √(2/3) = 0.8165 |
| (4,7) | 0.78 / 0.80 / 0.83 | 4.0e7 / 1.2e8 / 2.8e8 | trivial g ≥ √(4/7) = 0.756 |
| (4,5) | 0.95 / 0.99 | 3.2e5 / 1.1e6 | local radius at g* only 0.0009 |
| (3,7) | 0.67 / 0.685 / 0.70 / g* | 2.6e5 / 9.1e5 / 2.5e6 / 2.9e6 | |

At ≈ 6 ms per LP and 3 cores (~3 hours), the budget was ≈ 5e6 LPs. So the full (4,6) and (4,7) proofs need roughly
10–100× more than this method can do here, and even a non-trivial (4,6) bound (g ≥ 0.85) would have taken most of the
budget. Measured for (4,6) at g*: one root box, 24,000 LPs in 150 s, with 17 untouched subtrees of width 1–2 left.
I therefore spent the compute on (3,7) and then on a bound for (4,5).

### 9.5 (3,7): rigorous bracket  1.4248776678 ≤ f(3,7) ≤ 1.4347203

**Theorem (computer-assisted).** Every orthonormal 7×3 matrix U has max_j ‖row_j(U)‖₁ ≥ G = 6278017880554471/2⁵³
(= the double 0.697, = 0.69699999999999995…). Hence f(3,7) ≤ 1/G < 1.4347203. With §9.1:
**1.42487766787 ≤ f(3,7) ≤ 1.43472023** (conjectured value = the lower bound, root of f⁸+4f⁷−4f⁶−24f⁵+2f⁴+36f³−8f²−8f+25).

Run (`bb_general.py`, RELAX=rlt, SPLIT=gap, root U11 ≥ 3/8, 64 root boxes via `queue_run.sh`, 3 workers):
- roots 0, 1, 2 were run at the full target G₀ = 0.70181463472205 ≥ g* with local balls R_LOC = 0.006 (lemma proved
  for R = 0.0065): 275,434 LPs, 1,667 CPU-s; root 4 at 0.698: 42,421 LPs; the other 60 roots at 0.697:
  2,234,447 LPs, 11,281 CPU-s (≈ 200 s per root box near an optimum image, ≈ 110 s otherwise).
- Total 2,552,302 LPs, ≈ 3.7 CPU-hours. Leaves: 1,264,217 LP, 23,900 linear-infeasible, 32 local; no unresolved box.
- Exact re-check (`verify_general.py`, 3 processes, ≈ 3 min): all 1,264,217 LP leaves, 23,900 linear leaves and 32
  local leaves PASS, 0 failures; smallest margin (bound − target) 4.9×10⁻⁷ (`logs/general/verify37_g*.log`).
  `cover_check.py`: the 64 files cover all 64 root boxes, each complete; bound = min target = 0.697
  (`logs/general/cover37.log`, which also lists the sha256 of every leaf file). The leaf files (≈ 4 GB) are in
  /home/user/runs/{q37,q37c,probe37} on the worker machine and are not kept; they can be regenerated.
- Why not the full value: the three roots run at g* cost 40k, 116k and 119k LPs (one more root was stopped at > 120k);
  48 of the 64 root boxes touch one of the 224 optimum images, so the full proof would need roughly 6–8 million LPs
  (≈ 10 CPU-hours here). The local lemma is in place (R = 0.0065, or 0.0095 with v2), so a longer run of the same
  pipeline at target 0.70181463472205 should finish the proof. A first pass at target 0.685 (61 roots, 683,989 LPs)
  was superseded by the 0.697 pass and not re-checked.

### 9.6 (4,5), (4,6), (4,7)

- **(4,5).** Lower bound f(4,5) ≥ 1.00083944685934978860 (Krawczyk existence proof of the staircase optimum,
  `code/lower_exact_45.py`); 1/f is the unique root in the certified interval of the irreducible degree-28 polynomial in the log
  (minimal polynomial of f: 16384f²⁸ − 311296f²⁶ + … − 21600f² + 10000). Free upper bound: an m-cube contains an
  (m−1)-cube of the same edge, so f(4,5) ≤ f(3,5) = 2√2 − √3 = 1.09638 (proved in §1–5). B&B: see §9.7.
  The full proof looks hard: the optimum is only weakly sharp (first-order margin 0.0036) and the local lemma radius is 0.0009.
- **(4,6).** f(4,6) ≥ 3√2/4 (exact); local lemma R = 0.085 (v2). Upper: only the trivial f ≤ √(3/2) = 1.2247
  (from Σ_j‖row_j‖₂² = m). The B&B is far out of reach here (§9.4).
- **(4,7).** f(4,7) ≥ 3/√2 − 1 (exact); local lemma R = 0.045 (v2). Upper: only the trivial √(7/4) = 1.3229. Out of reach (§9.4).

### 9.7 (4,5): rigorous bracket  1.0008394469 ≤ f(4,5) ≤ 1.0309279

**Theorem (computer-assisted).** Every orthonormal 5×4 matrix has max row ℓ1-norm ≥ G = 4368491638549381/2⁵² (the double
0.97). Hence f(4,5) ≤ 1/G < 1.0309279 (better than f(4,5) ≤ f(3,5) = 1.0964). Run: `bb_general.py` RELAX=rlt SPLIT=gap,
root U11 ≥ 7/16, no local balls, 64 roots, 3 workers, 19:30–19:53 UTC: 731,052 LPs, 4,094 CPU-s (≈ 65 s per root box).
Leaves: 365,558 LP leaves, all PASS in the exact re-check (smallest margin 9.0×10⁻⁶), all 64 roots covered
(`logs/general/bb45_roots.log`, `verify45_g*.log`, `cover45.log` with sha256 of the leaf files; files not kept, 1.3 GB).

### 9.8 verify.py fix (tamper test for (3,5))

Removing one leaf (leaves_lp[500]) from main35_w3.pkl: the original `verify.py` did not stop — when a node is neither a
leaf nor narrower than the smallest leaf it keeps bisecting, so a missing leaf of width 0.25–0.5 explodes into
exponentially many sub-boxes (3.3 million "uncovered box" lines in 240 s, killed by the timeout). Fix (small edit to
`verify.py`): before the replay, compute the set of all ancestors of the stored leaves in the deterministic bisection
tree (`internal_nodes`); a replayed node that is neither a leaf nor an ancestor is reported as uncovered at once and not
split. Result: the tampered file gives exactly one "uncovered box" (the removed leaf, reported 30 s after start) and
TOTAL … FAIL (fail = 1) after 2 minutes; the untampered main35_w3.pkl still gives PASS (80,646 LP leaves, 97 s).
Log: `logs/general/tamper35.log`. (`verify_general.py` was built with the same safeguards and was tested the same way.)

### 9.9 Summary of this round

| (m,n) | lower bound (exact cube) | upper bound proved | status |
|---|---|---|---|
| (3,7) | 1.4248776678703 (degree-8 algebraic, exact check) | 1.4347203 (B&B, exact re-check) | bracket; full proof estimated ≈ 10 CPU-h with the same pipeline |
| (4,5) | 1.0008394468593 (degree-28 algebraic, Krawczyk) | 1.0309279 (B&B, exact re-check) | bracket; local radius only 0.0009 |
| (4,6) | 3√2/4 = 1.0606601717798 (exact) | trivial √(3/2) = 1.2247 | B&B estimated 10–100× beyond this budget |
| (4,7) | 3/√2 − 1 = 1.1213203435596 (exact) | trivial √(7/4) = 1.3229 | same |

All closed forms of the conjectured optima are the numerical optima (1000 random starts each, `logs/numeric_m*_n*.json`);
that they are the global optima is proved only for (3,5) (§1–5). Nothing here has been posted anywhere.

## 10. Lean (lower bound and reformulation), 2026-12-22

`lean/` (Lean v4.34.1, Mathlib v4.34.1; build: `lake exe cache get && lake build && lake env lean Check.lean`, 27 s on one core).
- `CubeInCube.CubeFits m n s`: ∃ corner c and U with UᵀU = 1 such that c + s·U x ∈ [0,1]^n for all x ∈ [0,1]^m.
- `cubeFits_iff (hs : 0 ≤ s) : CubeFits m n s ↔ ∃ U, UᵀU = 1 ∧ ∀ j, s · Σ_i |U j i| ≤ 1` (the reformulation of §3).
- `cubeFits_3_5 : CubeFits 3 5 (2√2 − √3)` (the lower bound of §4).
- Axioms: propext, Classical.choice, Quot.sound only; no sorry, no native_decide. Output in `logs/lean_check.log`.
The upper bound (§5) is not formalised.

## 11. f(3,7) at the exact value — worker report, 2026-12-22 (19:57–22:50 UTC)

**Theorem (computer-assisted).** f(3,7) = 1/g* = 1.4248776678703154574…, the root of
f⁸+4f⁷−4f⁶−24f⁵+2f⁴+36f³−8f²−8f+25 described in §9.1 (g* = 0.70181463472204163273… is the root of
25y⁸−8y⁷−8y⁶+36y⁵+2y⁴−24y³−4y²+4y+1 in the isolating interval of `opt_defs.py`).
Lower bound: the explicit cube of §9.1 (exact check). Upper bound: every orthonormal 7×3 U has max row ℓ1-norm ≥ g*.
This replaces the bracket of §9.5.

Proof structure (upper bound). Canonical form (§5) with U₁₁ = max|U_ji| ≥ 1/√7 > 3/8; root box U₁₁ ∈ [3/8, 1] split into
64 root boxes. Each root box is covered by leaves of three kinds:
- LP leaves (RLT relaxation `bb_rlt.py`, target constant T = G₀): exact weak-duality bound ≥ G₀, so no U in the box has
  max row ℓ1-norm < G₀. G₀ = 0.70181463472205 = 3160692127417385/2⁵² (the exact value of the double); G₀ ≥ g* is checked with
  60-digit interval arithmetic on the isolating interval (G₀ − g* ≈ 8.4×10⁻¹⁵; `f37_status.py`, field `G0_ge_gstar`).
- linear-infeasible leaves (no canonical U in the box);
- local leaves: box inside the max-norm ball of radius 0.0095 around an exact signed-permutation image of the optimum W,
  where g ≥ g* by the v2 local lemma (§9.2, `logs/local_general2_verify.log`). The B&B used R_LOC = 0.0094 (roots 0–2: 0.006).
Hence g(U) ≥ min(G₀, g*) = g* for all orthonormal U.

Run. `bb_general.py` / `bb_general_fast.py`, RELAX=rlt, SPLIT=gap, target G₀, lo0 = 3/8, work queue over the 64 roots
(`code/queue_run37_exact.sh`, then `code/queue_run37_fast.sh`), 3 processes, OMP_NUM_THREADS=1, 19:59–22:46 UTC (2 h 47 min wall).
Roots 0, 1, 2 are the files of the earlier run at the same target (§9.5; still on disk, re-verified here).
- Total 9,846,136 LPs, 27,982 CPU-s of branch-and-bound (≈ 7.8 CPU-hours, incl. 1,667 s for roots 0–2 from the earlier run).
- Leaves: 4,716,072 LP, 409,960 linear-infeasible, 4,096 local (5,130,128 in all); no unresolved box, no time-out.
- 48 of the 64 roots have local leaves (32 roots with 16 local leaves, 16 roots with 224; 16 roots none), per-root data in
  `logs/general/bb37_exact_roots.log`.
  Per root: 34k (root 63) to 340k (root 25) LPs; smallest box width split near an optimum 1/64 (with R_LOC 0.0094) vs 1/128 before.
- Speed-up (from 20:25 on): `code/fastlp.py` builds exactly the rows of `bb_rlt.build_rows` / `bb_rlt.var_bounds` with numpy
  (same order and float values: 2,064 boxes, 0 mismatches, `logs/general/fastlp_test37.log`) and solves with highspy,
  warm-started from the parent's basis; `bb_general_fast.py` is `bb_general.py` with this solve (same tree logic, same
  output format). ≈ 2.1× faster (≈ 400 vs 190 LPs/s per core). Roots 0–3, 25, 51 used the old code (1.22M LPs), the other
  58 roots the fast code (8.62M LPs). The verifier is unchanged and does not use fastlp (it rebuilds every row itself).
  Smoke test: a (3,5) run with bb_general_fast.py at target 0.9 passes verify_general.py.

Exact re-check. Each root was verified with `verify_general.py 0.0095 rootK_w0.pkl` right after it finished
(tree replay + exact integer weak-duality bound for every LP leaf, interval check of every local leaf against the exact
image, linear leaves re-checked): **64/64 PASS, 0 failures**; 4,716,072 LP leaves, 409,960 linear leaves, 4,096 local leaves
checked; smallest margin (bound − G₀) 8.3×10⁻⁸ (`logs/general/verify37_exact.log`).
`cover_check.py 3 7 3/8` on the 64 files: every root covered once, all complete, target G₀ for all (`logs/general/cover37_exact.log`,
"COVER OK"). sha256 of every leaf file: `logs/general/f37_exact_sha256.txt` (identical to the hashes in the cover log).
Per-root status (all "certified"): `logs/general/f37_exact_status.json`. Tamper tests on root 63 (`logs/general/tamper37_exact.log`):
one LP leaf removed → FAIL; all duals zeroed → all 16,753 LP leaves fail.

Files: leaf files (15 GB) in /home/user/runs/q37x (roots 0–2 are symlinks to /home/user/runs/q37), not in the project folder;
they are regenerated by the queue scripts (≈ 2.5 h on 3 cores). New code: `code/fastlp.py`, `code/fastlp_test.py`,
`code/bb_general_fast.py`, `code/queue_run37_exact.sh`, `code/queue_run37_fast.sh`, `code/f37_status.py`.
Caveat: as for (3,5), the checkers (verify_general.py, local_general2.py, cover_check.py, opt_defs.py) are our own Python;
not formalised. Nothing has been posted anywhere.

## 12. f(4,6) = 3√2/4 (and f(4,5), a bound for f(4,7)) — worker report, 2026-12-23 (00:35–03:00 UTC)

**Theorem (computer-assisted).** f(4,6) = 3√2/4 = 1.0606601717798212866…, i.e. g(4,6) = 2√2/3. So the largest 4-cube in the
unit 6-cube has the same edge as the largest square in the unit 3-cube (two copies of that square, §9.1).
Lower bound: the explicit cube of §9.1 (sympy, exact). Upper bound (new): every orthonormal 6×4 U has max row ℓ1-norm ≥ 2√2/3.
This replaces the trivial f(4,6) ≤ √(3/2) of §9.6. (Same caveat as before: our own Python checkers, not formalised.)

### 12.1 What changed (the tree is ~1000× smaller than the §9.4 estimate)

New code (new files only; nothing earlier was edited): `code/bb46.py` (B&B driver, any (m,n)), `code/bb_canon2.py`
(canonical form v2), `code/bb_rlt2.py` (extra LP rows), `code/fastlp2.py` (fast rows + highspy), `code/images2.py`
(optimum images in form v2), `code/verify46.py` (exact re-check = `verify_general.py` + the three changes),
`code/cover46.py`, `code/queue46.sh`, `code/knuth46.py`, `code/canon2_test.py`.

1. **Canonical form v2 ("pivoted"), `bb_canon2.py`.** Instead of sorting column 1 and row 1 (§5), choose pivots greedily:
   U_kk = max{|U_ji| : j ≥ k, i ≥ k} for k = 1..m; signs: U_kk ≥ 0, superdiagonal U_{k,k+1} ≥ 0, and rows m+1..n have
   U_jm ≥ 0 sorted decreasingly. Every U is a signed row/column permutation of such a matrix (greedy construction,
   sign count in the docstring). LP rows: |U_ji| ≤ U_kk with k = min(j,i), U_{k+1,k+1} ≤ U_kk, and the order of rows > m.
   The linear-infeasibility test does interval propagation on these rows (max/min only, exact in floats).
   In form v1 the small row-1 / column-1 entries carry the ordering, which the boxes cannot use; in v2 all m pivots are large
   and every other entry is bounded by a pivot.
2. **Root box lemma (`bb_canon2.root_box`).** For canonical U with g(U) ≤ G: Σ over the block rows ≥ k, cols ≥ k of U_ji² is
   (m−k+1) − Σ_{j<k} Σ_{i≥k} U_ji² ≥ (m−k+1) − Σ_{j<k}(G−U_jj)², and each block row has Σ U² ≤ U_kk·G, so
   U_kk ≥ [(m−k+1) − Σ_{j<k}(G−lo_j)²]/((n−k+1)G) =: lo_k; entries right of a pivot: |U_ji| ≤ G − U_jj; entries below
   pivot i: Σ U_ji² ≤ 1 − U_ii²; all |U| ≤ U_11 ≤ G. All bounds are multiples of 2⁻¹² checked in exact rationals
   (asserts in the code). For (4,6) at G = g*: U_11 ≥ 0.707, U_22 ≥ 0.624, U_33 ≥ 0.488, U_44 ≥ 0.225, row-1 off-pivot
   entries ≤ 0.237.
3. **Extra LP rows (`RELAX=rlt3`, `bb_rlt2.py`).** With z = |U| and box bounds zl ≤ |x| ≤ zu (zu also ≤ u_11):
   w_jpp ≤ zu·z_jp (x² ≤ M|x|); a_jpq ≥ McCormick lower envelopes of z_jp z_jq; w_jpp ≥ tangents of z² at zl, zu, mid.
   `fastlp2.py` builds the same rows with numpy (`python3 fastlp2.py [3]`: 300 random boxes, 0 mismatches against the
   exact builder, also for v2 static rows).

Effect (Knuth estimates, `knuth46.py`, (4,6)): v1 + root lemma + rlt2: 1.5e6 nodes at G = 0.85, 1.2e7 at 0.90 (§9.4: 3.2e6 / 2.0e7);
rlt3: 1.3e6 / 7.0e6 (0.88) / 1.5e7 (0.90); **v2 + rlt3: 5.5e3 at 0.88, 1.2e4 at 0.90, 6.3e4 at 0.93, 9.8e4 at 0.94.**
Cross-check on (3,5): the full proof at G = 0.91209558646302 with v2 + rlt3 + local balls (R_LOC 0.044, lemma 0.0492, 8 v2 images)
took **15,892 LPs, 38 s on one core** (§5: 647,566 LPs); `verify46.py 0.0492`: 7,778 LP + 336 linear + 64 local leaves, PASS,
smallest margin 6.9×10⁻⁵.

### 12.2 Run

Target G = 0.94280904158207 = 4246034448350545/2⁵²; 9G² ≥ 8 checked in exact rationals, G − 2√2/3 = 6.65×10⁻¹⁵
(`logs/general/f46_target_check.log`; the verifier also asserts G ≥ g* in 60-digit interval arithmetic). Local balls: the 16
v2-canonical images of the optimum W (`images2.py`), R_LOC = 0.084 < 0.085 = proved radius of the v2 local lemma (§9.2,
`logs/local_general2_verify.log`, "(4,6) R=0.085 … LEMMA HOLDS"). `queue46.sh`, CANON=2, RELAX=rlt3, SPLIT=gap, 64 root boxes
(bisections of the root box), 3 processes, OMP_NUM_THREADS=1, 00:56:50–02:02:07 (65 min wall) UTC (the machine was shared with another
project's processes, so the processes got ≈ 45–80% of a core).
- **1,884,383 LPs, 10,547 CPU-s** (≈ 2.9 CPU-hours; 14.5k–44.5k LPs per root). Leaves: 914,534 LP, 38,995 linear-infeasible, 16,384 local (32 roots with 128 and 32 with 384; every root box meets an optimum ball); no unresolved box, no time-out, no LP failure.
- Each root was re-checked by `verify46.py 0.085` as soon as it finished: **64/64 PASS, 0 failures**; 914,534 LP leaves (exact integer weak-duality bound ≥ G), 38,995 linear leaves, 16,384 local leaves (interval check against the exact images); smallest margin (bound − G) 1.9×10⁻⁶.
- `cover46.py 4 6 2` on the 64 files: "COVER OK", every root covered once, all complete, one target G for all.
- Per-root data with sha256 of each leaf file: `logs/general/f46_roots.log`; verify logs: `logs/general/verify46_exact.log`;
  cover: `logs/general/cover46.log`. Leaf files in /home/user/runs/q46x (not in the project folder; regenerated by
  `queue46.sh` in ≈ 65 min on 3 cores).

Proof structure (upper bound). Suppose some orthonormal U has g(U) < g*. Bring it to form v2; since g(U) ≤ G it lies in the root box,
hence in one leaf. An LP leaf is impossible (all rows hold for U with z = |U|, w, a = products, slacks 0, so the LP value is ≤ g(U) < G,
while the exact weak-duality bound is ≥ G); a linear leaf contains no canonical point; a local leaf lies in the 0.085-ball around an
image of W, where g ≥ g* by the local lemma. Contradiction, so g(4,6) ≥ g* = 2√2/3 and f(4,6) ≤ 3√2/4.

Sanity / soundness checks (`logs/general/f46_checks.log`):
- above the optimum the method does not close: (3,5) at 0.915 > g*(3,5): 18,998 unresolved boxes in 300 s; (4,6) root 0 at 0.95,
  no local balls: 4,147 unresolved boxes in 150 s;
- canonical form v2: `canon2_test.py` canonicalises W and 20,000 random orthonormal matrices for each of (4,6), (3,5), (3,7)
  and checks the v2 rows and root box: 0 failures (`logs/general/canon2_test.log`);
- tamper tests on root 0 (`verify46.py`): one LP leaf removed → FAIL; all duals zeroed → all 7,134 LP leaves fail;
  target changed to 0.96 → FAIL (root boxes no longer match).
- Superseded: a first run with form v1 at G = 0.85 (15 roots done, all verified) was stopped when v2 was found; not used.
  A (3,7) re-run with v2 at G₀ (one process) was stopped after 283,176 LPs to free the core; incomplete, not used.

### 12.3 Bonus: f(4,5) at the exact value (same pipeline, 02:03–02:37 UTC)

**Theorem (computer-assisted).** f(4,5) = 1.00083944685934978860… (the Hervay staircase value of §9.1, root of the degree-28
polynomial in `logs/lower_exact_45.log`). Lower bound: §9.6 (Krawczyk). Upper bound: every orthonormal 5×4 U has max row
ℓ1-norm ≥ g*(4,5) = 0.99916125722064214566…. This replaces the bracket f(4,5) ≤ 1.0309279 of §9.7.
- First a quick run at G = 0.998 (64 roots, one process, no local balls): 44,575 LPs, 165 s; `verify46.py`: 22,056 LP + 527
  linear leaves PASS; `cover46.py`: COVER OK, i.e. f(4,5) ≤ 1/0.998 = 1.002004 (`logs/general/f45_998.log`). Superseded by:
- Exact run: G = 0.99916125722065 = 8999644531403911/2⁵³ ≥ g* (the verifier asserts this against the Krawczyk enclosure of g*:
  [0.99916125722064214566159660006252117854…, …] < G), local balls R_LOC = 0.00089 < 0.0009 = proved v2 lemma radius
  (`logs/local_general2_verify.log`: "(4,5) R=0.0009 … LEMMA HOLDS"), around the 8 v2 images of the Krawczyk-enclosed optimum.
  `queue46b.sh` (MN="4 5"), CANON=2, RELAX=rlt3, 3 processes. **1,403,377 LPs, 4,752 CPU-s**; the 8 roots that contain an
  optimum image (18, 19, 28, 29, 36, 37, 42, 43) took 147k–184k LPs each, the other 56 roots 0.2k–9k.
  Leaves 678,376 LP, 46,625 linear, 64 local; **verify46.py 0.0009: 64/64 PASS, 0 failures**, smallest margin 1.7×10⁻⁹;
  `cover46.py 4 5 2`: COVER OK. Logs: `logs/general/f45_roots.log` (per root, with sha256), `verify45_exact.log`,
  `cover45_exact.log`, `f45_sha256.txt`. Leaf files: /home/user/runs/q45x (3.1 GB, not in the project folder).

**(4,7), bonus bracket (02:39–02:52 UTC).** Every orthonormal 7×4 U has max row ℓ1-norm ≥ G = 7566047373982433/2⁵³ (the double
0.84), so **3/√2 − 1 = 1.1213203 ≤ f(4,7) ≤ 1.1904762** (was: trivial √(7/4) = 1.3229). Same pipeline, no local balls, 3 processes:
367,128 LPs, 1,989 CPU-s; 183,596 LP leaves; `verify46.py`: 64/64 PASS, smallest margin 1.2×10⁻⁵; `cover46.py 4 7 2`: COVER OK
(`logs/general/f47_084_roots.log`, `verify47_084.log`, `cover47_084.log`, `f47_084_sha256.txt`; leaf files /home/user/runs/q47).

### 12.4 Next steps

(The first item is superseded: f(4,7) = 3/√2 − 1 is proved in §13 without a branch and bound.)

- (4,7) at the exact value: local radius 0.045 is proved (§9.2); Knuth estimates with v2 + rlt3: 4.7e4 nodes at 0.80, 2.9e5 at
  0.84 (real run: 3.7e5), 1.0e6 at 0.86, 3.5e6 at 0.88 (g* = 0.8918); a run at g* with local balls R_LOC 0.044 looks like
  ~5–20 CPU-hours — try it with `queue46b.sh` (MN="4 7", TARGET just above g*, RLOC=0.044, RLEM=0.045; images2.py gives the
  v2 images). (3,7) with v2 would be an independent re-check of §11 (a partial run reached 283k LPs with 60 boxes left).
- Formalisation: canonical form v2 and the root-box lemma are short arguments; the leaf certificates are rational LP duals.

## 13. Exact formula for n ≡ −d (mod m), d | m, and Shultz's question (30–31 December 2026)

The proofs are in *The largest m-cube in the unit n-cube when n ≡ −d (mod m), d | m, and a question of Shultz* ([A] in
README.md), https://doi.org/10.5281/zenodo.25807853. This section lists the statements, the files and the checks. No branch and bound is used.

### 13.1 Statements

- **Theorem 1.** If d | m, p = m/d, q ≥ 1 and n = (q+1)m − d, then f(m,n)² = q + (p−1)/(√p+√2)².
  So f(4,7) = 3/√2 − 1, f(4,6) = 3/(2√2), f(3,3q+2)² = q + 10 − 4√6, and f(km,kn) = f(m,n) for all these pairs and all k.
- **Theorem 2.** Upper bounds for every ratio n/m = q + ρ. With δ = 1 − ρ: f² ≤ q + ρ²/2 for ρ ≤ 1/2;
  f² ≤ q + ρ²/2 + ρ − 1/2 for ρ ≥ 1/2; f² ≤ q + (1−δ)/(1+√(2δ))² for 0 < δ ≤ 0.3735….
- **Theorem 3.** 1 − f(m,n)⁻² ≤ e^(14−2n/(n−m)) for m < n; so f(k(n−1),kn)² ≤ 1/(1−e^(14−2n)) for all k and n ≥ 8.
- **Theorem 4 (Shultz's question).** f(m,n+m)² = f(m,n)² + 1 for all n ≥ 25m⁴. Equality holds for all n ≥ m only if
  m ≤ 2; for m ≥ 3 it fails for some n = qm+1 with 1 ≤ q ≤ 2m−4.
- **Theorem 5.** A recursive construction for 1 < n/m < 2, and a conjecture on when it is optimal. The conjecture gives
  f(5,7)² = 1.0243506403…, f(5,8)² = 298 − 72√17 and f(6,8) = f(3,4).

Source of the question: K. R. Pechenick DeVicci Shultz, preprint NSF-ITP-13-142 (2013), inequality on p. 27, question on
p. 53. The value f(3,7) of §11 already gives the smallest counterexample: f(3,7)² = 2.03027636839555 >
f(3,4)² + 1 = 2.01492478937849. For m = 3 Ligocki's values of f(3,n) show that equality fails only for n = 4 and
n = 7; his notes list the extension of such a finiteness statement to all m as an open problem.

### 13.2 What this changes in §§1–12

- (4,7): settled. The branch-and-bound run proposed in §12.4 is not needed.
- (3,5), (4,6): second proofs, without computer search and verified in Lean. (4,5) is also covered by Xiang and Yao.
  Of the values in §§1–12 only f(3,7) still needs the branch and bound here; Ligocki has an independent proof.
- With n ≤ 8, only (5,7), (5,8) and (6,8) remain open.

### 13.3 Lean

`lean/CubeInCube/`: `HubStar.lean`, `HubStarExact.lean`, `HalfInteger.lean`, `Main.lean` (Theorem 1), `Shift.lean`
(Theorem 4(a)). Clean build of 8,932 jobs with no warnings; no `sorry`; every checked theorem depends only on `propext`,
`Classical.choice` and `Quot.sound` (`logs/lean_check.log`). Not formalised: Theorem 2 for ρ > 1/2 in part (a) and for
s > 9/40 in part (b), Theorems 3, 4(b) and 5, and the equivalences in Proposition 2.2 of the paper.

### 13.4 Numerical tests of the written proofs (`logs/hubstar/`)

- `check_hubstar_proof.py 120 7`: runs the proof of the hub-star bound on random matrices and checks every inequality.
  135,695 matrices, 34,300 row eliminations, no violation.
- `check_shift.py`: algebraic identities (sympy); the reduction lemma on 400 random families; the whole reduction on six
  matrices with no pure column, the largest of size 5 × 4004: at most 336 mixed columns remain, every unit vector occurs
  at least 137 times, rows stay orthogonal to 1e-10; the failure for every 3 ≤ m ≤ 200. PASS.
- `check_recursion.py`: Theorem 1 covers 865 of the 2,200 entries of Ligocki's table (commit 7f0baee) and agrees with all
  of them. The recursion with g from Theorem 1 applies to 227 pairs: 222 agree with the table, in 5 the table value is smaller,
  in none larger.

### 13.5 Data (`numeric-logs/hubstar/`)

- `improved_lower_bounds.csv`: 121 entries of that table with a larger cube (direct sums, identity blocks, Theorem 5, and one
  cube from a local search).
- `cube_21_53.csv`: that cube, a 21 × 53 matrix, f(21,53)² ≥ 2.1250205801 (table: 2.1250074722).
- In the table, 700 of the 1,875 pairs (m,n), (m,n+m) with n+m ≤ 100 satisfy f(m,n+m)² ≥ f(m,n)² + 1 strictly. For
  3 ≤ m ≤ 7 the largest such n is (2m−4)m + 1, that is 7, 17, 31, 49, 71.

### 13.6 Open

- f(km,kn) = f(m,n) in general; smallest open case f(6,8) = f(3,4). It is equivalent to f being a nondecreasing function
  of n/m.
- Is n = (2m−4)m + 1 the last failure of equality in Theorem 4 for every m ≥ 3?
- The conjecture after Theorem 5, in particular (5,7) and (5,8).
