# Lean 4 proof: f(3,5) ≥ 2√2 − √3 (and the exact reformulation)

Lean v4.34.1, Mathlib v4.34.1. No `sorry`, no `native_decide`, no extra axioms.

- `CubeInCube/Basic.lean`
  - `CubeFits m n s`: there is a corner `c ∈ ℝⁿ` and `U ∈ ℝ^{n×m}` with `Uᵀ U = 1` (orthonormal edge
    directions) such that `c + s·U x ∈ [0,1]^n` for every `x ∈ [0,1]^m`.
  - `cubeFits_iff (hs : 0 ≤ s) : CubeFits m n s ↔ ∃ U, Uᵀ * U = 1 ∧ ∀ j, s * ∑ i, |U j i| ≤ 1`
    (section 3 of REPORT.md: f(m,n) = 1/g(m,n); the centre (1/2,…,1/2) is used for "⇐").
- `CubeInCube/F35.lean`
  - explicit `U35` (section 4), `a = (2√3 − √2)/10`, `b = √2/2 + a`;
    `U35_orthonormal : U35ᵀ * U35 = 1`, `U35_rowSum : ∑ i, |U35 j i| = (2√2 + √3)/5`,
    `a35_quad : 5a² + √2 a − 1/2 = 0`, `s35_mul : (2√2 − √3)(2√2 + √3) = 5`.
  - **`cubeFits_3_5 : CubeFits 3 5 (2 * √2 - √3)`**

Build (from this folder; toolchain from the GitHub release linked with `elan toolchain link`,
Mathlib from the cache):

    lake exe cache get && lake build && lake env lean Check.lean

Output of `Check.lean` (also in `../logs/lean_check.log`):

```
def CubeInCube.CubeFits : ℕ → ℕ → ℝ → Prop :=
fun m n s =>
  ∃ c U,
    U.transpose * U = 1 ∧
      ∀ (x : Fin m → ℝ),
        (∀ (i : Fin m), 0 ≤ x i ∧ x i ≤ 1) → ∀ (j : Fin n), 0 ≤ c j + s * U.mulVec x j ∧ c j + s * U.mulVec x j ≤ 1
@cubeFits_iff : ∀ {m n : ℕ} {s : ℝ},
  0 ≤ s → (CubeFits m n s ↔ ∃ U, U.transpose * U = 1 ∧ ∀ (j : Fin n), s * ∑ i, |U j i| ≤ 1)
cubeFits_3_5 : CubeFits 3 5 (2 * √2 - √3)
'CubeInCube.cubeFits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CubeInCube.cubeFits_3_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Build time (2026-12-22, one core via `taskset -c 0`, Mathlib oleans from cache): `lake build` 27 s wall
(Basic 8 s, F35 8 s), `Check.lean` 5 s. No warnings.

Only the lower bound is formalized; the upper bound f(3,5) ≤ 2√2 − √3 (section 5, branch and bound) is not.
