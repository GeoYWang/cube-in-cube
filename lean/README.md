# Lean 4 proofs for the cube-in-cube problem

Lean v4.34.1, Mathlib v4.34.1. No `sorry`, no `native_decide`, no axioms beyond `propext`, `Classical.choice`,
`Quot.sound` (output of `Check.lean`: `../logs/lean_check.log`).

`CubeFits m n s` says that an `m`-cube of edge `s` fits in `[0,1]^n`: there is a corner `c ∈ ℝⁿ` and `U ∈ ℝ^{n×m}` with
`Uᵀ U = 1` such that `c + s·U x ∈ [0,1]^n` for every `x ∈ [0,1]^m`. The largest edge is
`f m n = sSup {S | 0 ≤ S ∧ CubeFits m n S}`.

| File | Contents |
|---|---|
| `CubeInCube/Basic.lean` | `CubeFits`, `cubeFits_iff` (`f = 1/g`, REPORT.md §3) |
| `CubeInCube/F35.lean` | explicit 3-cube in the 5-cube, `cubeFits_3_5` (REPORT.md §4) |
| `CubeInCube/HubStar.lean` | hub-star upper bound: `Hub.pivot_bounds`, `Hub.eliminate`, `Hub.row_bound`, `Hub.col_bound`, `Hub.terminal`, `Hub.potential` |
| `CubeInCube/HubStarExact.lean` | `CubeFits.sq_le` (upper bound for all ratios, parameter `s ≤ 9/40`), the constructions, `hubStar_isGreatest` (p ≥ 3), `f47` |
| `CubeInCube/HalfInteger.lean` | `Half.count`, `CubeFits.sq_le_of_le_half`, `half_isGreatest`, `f46` |
| `CubeInCube/Main.lean` | `f`, `main_isGreatest`, `f_main`, `scale_invariance`, `f_4_7`, `f_4_6`, `f_3_5` |
| `CubeInCube/Shift.lean` | Shultz's question: `Shift.moments`, `Shift.block_replace`, `f_add_ge`, `f_add` |

Main statements (`p, q, k, m ≥ 1`):

```
theorem f_main :
    f (k * p) (k * ((q + 1) * p - 1)) = √(q + (p - 1) / (√p + √2) ^ 2)
theorem scale_invariance :
    f (k * p) (k * ((q + 1) * p - 1)) = f p ((q + 1) * p - 1)
theorem f_4_7 : f 4 7 = 3 / √2 - 1
theorem f_4_6 : f 4 6 = 3 / (2 * √2)
theorem f_3_5 : f 3 5 = 2 * √2 - √3
theorem f_add_ge (m ≤ n) : f m n ^ 2 + 1 ≤ f m (n + m) ^ 2
theorem f_add (25 * m ^ 4 ≤ n) : f m (n + m) ^ 2 = f m n ^ 2 + 1
```

Build from this folder:

    lake exe cache get && lake build && lake env lean Check.lean

Not formalised (numbering of the paper [A], see `../README.md`): Theorem 2(a) for ρ > 1/2, Theorem 2(b) for s > 9/40,
Theorems 3, 4(b) and 5, Proposition 2.2; and the branch-and-bound proofs of REPORT.md §§5–12.
