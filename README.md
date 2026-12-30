# Largest m-cube in the unit n-cube

f(m,n) is the largest edge of an m-dimensional cube contained in the unit n-cube (Croft–Falconer–Guy,
*Unsolved Problems in Geometry*, 1991). This repository holds the code, logs and Lean files of two papers:

- **[A]** *The largest m-cube in the unit n-cube when n ≡ −d (mod m), d | m, and a question of Shultz* (31 December 2026),
  https://doi.org/10.5281/zenodo.25807853. Written proofs; the exact formula and the answer for large n are also
  verified in Lean 4. No computer search.
- **[B]** *The largest m-cube in the unit n-cube: exact values for (m,n) = (3,5), (3,7) and (4,6)* (30 December 2026,
  version 2.0: 31 December 2026), https://doi.org/10.5281/zenodo.25799405. Computer-assisted proofs: branch and bound
  with exact certificates.

Known before: f(1,n) = √n; f(m,n) = √(n/m) when m | n; f(2,n) = √((4n−3)/8) for odd n; f(3,4) = 1.00743…
(DeVicci Shultz). Xiang and Yao determined f(n−1,n) for all n. Ligocki has independently determined f(3,n) for all n,
by a partly computer-assisted proof.

## Results of [A]

1. **Exact formula.** If n = (q+1)m − d with q ≥ 1, d | m and p = m/d, then

       f(m,n)² = q + (p − 1)/(√p + √2)².

   | (m,n) | f(m,n) | remark |
   |---|---|---|
   | (4,7) | **3/√2 − 1 = 1.1213203435596…** | conjectured in [B] |
   | (4,6) | **3/(2√2) = 1.0606601717798…** | proof without computer search |
   | (3,3q+2) | **√(q + 10 − 4√6)** | q = 1 gives 2√2 − √3 |

   For all these pairs f(km,kn) = f(m,n) for every k. In general this conjecture of [B] is open; the smallest open
   case is f(6,8) = f(3,4).
2. **Shultz's question.** Shultz proved f(m,n+m)² ≥ f(m,n)² + 1 and asked whether equality always holds. It holds for
   all n ≥ 25m⁴. For every m ≥ 3 it fails for some n; the first failure is f(3,7)² = 2.03027… > f(3,4)² + 1 = 2.01492….
3. **Bounds and constructions.** Upper bounds for every ratio n/m, and a recursive construction of large cubes for
   1 < n/m < 2. This construction, direct sums, identity blocks and one local search improve 121 of the 2,200 lower bounds
   in Ligocki's table (`numeric-logs/hubstar/improved_lower_bounds.csv`).

With n ≤ 8 the only pairs for which f(m,n) is not known are (5,7), (5,8) and (6,8).

Lean theorems (`lean/`): `f_main` (the formula), `f_4_7`, `f_4_6`, `f_3_5`, `scale_invariance`, `f_add` (equality for
n ≥ 25m⁴). `lean/README.md` says what is not formalised. Numerical tests of the proofs: `code/check_hubstar_proof.py`,
`code/check_shift.py`, `code/check_recursion.py`, with logs in `logs/hubstar/`.

## Results of [B]

All four are computer-assisted proofs; every leaf certificate was re-checked in exact rational (integer) arithmetic by
our own checkers. These proofs are not formalised; the values for (3,5) and (4,6) are now also proved in Lean, by the
method of [A].

| (m,n) | f(m,n) | proof |
|---|---|---|
| (3,5) | **2√2 − √3 = 1.0963763171773128…** | explicit cube (exact; Lean) + branch and bound, 323,519 LP leaves, exact re-check |
| (3,7) | **1.4248776678703154574…**, root of f⁸+4f⁷−4f⁶−24f⁵+2f⁴+36f³−8f²−8f+25 | explicit cube (exact) + B&B, 4,716,072 LP leaves, exact re-check |
| (4,6) | **3√2/4 = 1.0606601717798212…** (= f(2,3)) | explicit cube (exact) + B&B, 914,534 LP leaves, exact re-check |
| (4,5) | **1.00083944685934978860…**, root of a degree-28 polynomial | Krawczyk existence proof of the optimum + B&B, 678,376 LP leaves, exact re-check |

f(4,5) equals the best scale of Hervay's staircase poses for the 5-cube; by Xiang and Yao it is the Nieuwland number ν(5).
f(4,6) = f(2,3): the optimal 4-cube is two copies of the optimal square in the 3-cube.
An earlier branch-and-bound bracket f(4,7) ≤ 1.1904762 (REPORT.md §12.3) is superseded by [A].

The sections from here to "Lower bounds" describe the method of [B].

## Reformulation

An m-cube with centre c, edge s and orthonormal edge directions (columns of an n×m matrix U, UᵀU = I) lies in
[0,1]^n iff s·Σ_i |U_ji| ≤ 2·min(c_j, 1−c_j) for every j, and c_j = 1/2 is optimal. Hence

    f(m,n) = 1 / g(m,n),   g(m,n) = min over UᵀU = I of max_j ‖row_j(U)‖₁.

This is proved in Lean (`lean/CubeInCube/Basic.lean`, `cubeFits_iff`).

## Proof structure (upper bounds)

1. **Canonical form.** Signed permutations of rows and columns preserve g, so U can be assumed in a normal form with a
   large pivot (`code/bb.py`, REPORT.md §5; the faster "pivoted" form v2 in `code/bb_canon2.py`, REPORT.md §12.1).
   A short lemma gives a root box that contains every canonical U with g(U) ≤ G.
2. **Local lemma.** Around each optimum W (and its symmetric images), every orthonormal U with ‖U − W‖_max ≤ R has
   g(U) ≥ g*. Proved by one small LP per facet of the max-norm ball, with interval weak duality (`code/local_lemma_verify.py`,
   `code/local_general2.py`; radii R = 0.0492 for (3,5), 0.0095 for (3,7), 0.085 for (4,6), 0.0009 for (4,5)).
3. **Branch and bound.** On each box, an LP relaxation (McCormick and RLT rows for the products U_jp U_jq) with the
   target G as a constant. An exact weak-duality bound ≥ G rules the box out. Boxes inside a local-lemma ball, or with
   no canonical point, are leaves too.
4. **Exact re-check.** `code/verify.py` ((3,5)), `code/verify_general.py` ((3,7)) and `code/verify46.py` ((4,5), (4,6))
   replay the bisection tree from the root boxes, rebuild every LP row from the box, round the stored dual vector to a
   dyadic rational and evaluate the weak-duality bound exactly. `code/cover_check.py` / `code/cover46.py` check that the
   64 root boxes are covered once each. The target G is a double with G ≥ g*, checked in 60-digit interval arithmetic.
   **How the bound combines.** LP leaves prove g ≥ G on their boxes; local leaves prove only g ≥ g* (the local lemma); since G ≥ g*, together they give g ≥ g*, i.e. f ≤ 1/g*. The older cover logs print `f <= 1/G` as their last line; that number is slightly below 1/g* and is not the bound (see `logs/COVER_NOTE.md`; the scripts now print the correct summary).

| (m,n) | LPs | LP leaves | exact re-check | logs |
|---|---|---|---|---|
| (3,5) | 647,566 | 323,519 | PASS, 0 failures | `logs/verify35_w*.log` |
| (3,7) | 9,846,136 | 4,716,072 | 64/64 roots PASS, COVER OK | `logs/general/verify37_exact.log`, `cover37_exact.log` |
| (4,6) | 1,884,383 | 914,534 | 64/64 roots PASS, COVER OK | `logs/general/verify46_exact.log`, `cover46.log` |
| (4,5) | 1,403,377 | 678,376 | 64/64 roots PASS, COVER OK | `logs/general/verify45_exact.log`, `cover45_exact.log` |

Soundness checks: removing one leaf makes the checker fail; zeroing the dual vectors makes every LP leaf fail; runs
just above the optimum do not close (`logs/general/tamper35.log`, `tamper37_exact.log`, `f46_checks.log`).
With the pivoted form v2, the whole (3,5) proof takes 15,892 LPs, 38 s on one core (`logs/general/f46_checks.log`).

**The leaf files are not in this repository** (0.6 GB for (3,5), 15 GB for (3,7), about 1–3 GB for the others).
Their sha256 hashes are in the logs (`logs/main35_pkl.sha256`, `logs/general/f*_sha256.txt`). They are regenerated by
the scripts below and then checked by the verifiers. The certificates for (3,5) (the §12.1 run), (3,7), (4,5) and (4,6)
are archived in a data-only format on Zenodo, https://doi.org/10.5281/zenodo.25728249, with a script that replays them with the verifiers here; the
(3,7), (4,5) and (4,6) files there rebuild pickles with exactly the hashes logged here.

## Lower bounds (optimal cubes)

- (3,5): with a = (2√3 − √2)/10 and b = 1/√2 + a, the 5×3 matrix in REPORT.md §4 is orthonormal and every row has
  ℓ1-norm (2√2 + √3)/5. Checked with sympy (`code/lower_exact.py`) and in Lean: `cubeFits_3_5 : CubeFits 3 5 (2√2 − √3)`.
- (3,7), (4,6), (4,7): exact checks in `code/lower_exact_general.py`, `code/opt_defs.py` (`logs/lower_exact_general.log`).
- (4,5): Krawczyk interval-Newton proof that the staircase optimum exists (`code/lower_exact_45.py`, `logs/lower_exact_45.log`).

## Running

Python 3 with numpy, scipy, mpmath, sympy; the fast B&B (`fastlp*.py`, `bb_general_fast.py`, `bb46.py`) also needs
`highspy`. The verifiers do not use the LP solver.

```
# Lean: reformulation, exact formula, equality for n ≥ 25m⁴ (Lean v4.34.1, Mathlib v4.34.1)
cd lean && lake exe cache get && lake build && lake env lean Check.lean

# Numerical tests of the proofs in [A]; the table is Exploration/Local in github.com/tjligocki/Rupert (commit 7f0baee)
python3 code/check_hubstar_proof.py 120 7
python3 code/check_shift.py --table PATH_TO/Rupert/Exploration/Local
python3 code/check_recursion.py PATH_TO/Rupert/Exploration/Local numeric-logs/hubstar/cube_21_53.csv

# (3,5), fastest route (pivoted form v2, one core, under a minute), then the exact check:
cd code
CANON=2 RELAX=rlt3 SPLIT=gap python3 bb46.py 3 5 0.91209558646302 0.044 /tmp/c35g 100000 $(seq -s, 0 63)
python3 verify46.py 0.0492 /tmp/c35g_w0.pkl
# (4,6), (4,5): queue46.sh / queue46b.sh run the 64 root boxes in parallel and verify each one
#   (about 3 CPU-hours for (4,6), 1.3 CPU-hours for (4,5)); usage at the top of each script.
# (3,7): queue_run37_fast.sh (about 8 CPU-hours), then verify_general.py and cover_check.py.
```

The exact command lines and parameters of every run are in the logs and in REPORT.md §5, §9–§12.

## Notes

- `REPORT.md` is the full research log (English): methods, every run, what did not work (a Lasserre relaxation), and
  numerical optima for other (m,n) in `logs/numeric_m*_n*.json`.
- Prior work checked on 2026-12-23: the numberdb catalogue (issue #491, 2 Dec 2026) lists only the classical cases as
  proved; web and GitHub issue/PR searches found no proof of these values.
- The checkers are our own Python. Nothing here is formally verified except the Lean files.
- The proofs of [A], its Lean files and its check programs were produced in a dialogue between the author and Claude
  (Anthropic), starting from the conjectures and numerical evidence of [B].

## References

- H. T. Croft, K. J. Falconer, R. K. Guy, *Unsolved Problems in Geometry*, Springer 1991.
- K. R. Pechenick DeVicci Shultz, *Largest m-cube in an n-cube: partial solution*, preprint NSF-ITP-13-142, Kavli
  Institute for Theoretical Physics, 2013 (results of 1996). The original address no longer works;
  [archived copy](https://web.archive.org/web/20231019095801/https://www.kitp.ucsb.edu/sites/default/files/preprints/2013/13-142.pdf).
- G. Huber, K. P. Shultz, J. E. Wetzel, *The n-cube is Rupert*, Amer. Math. Monthly 125 (2018) 505–512.
- Z. Xiang, R. Yao, *Polytope skeletons and Nieuwland constants*, arXiv:2612.43497.
- T. J. Ligocki, *Rupert: work on the generalized Rupert problem*, github.com/tjligocki/Rupert.
- B. Hervay, nopert-nieuwland-lean (staircase poses for the hypercube), github.com/bence-hervay/nopert-nieuwland-lean.

License: MIT (see `LICENSE`). 
