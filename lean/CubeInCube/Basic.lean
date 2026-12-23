import Mathlib

/-!
# The largest 3-cube in the unit 5-cube: lower bound `f(3,5) ≥ 2√2 − √3`

`CubeFits m n s` says that an `m`-dimensional cube of edge length `s` fits in the unit cube
`[0,1]^n`: there is a corner `c ∈ ℝⁿ` and an `n × m` matrix `U` with orthonormal columns
(`Uᵀ U = 1`) such that every point `c + s • U x` with `x ∈ [0,1]^m` lies in `[0,1]^n`.
-/

open Finset Matrix

namespace CubeInCube

/-- An `m`-cube of edge `s` (corner `c`, orthonormal edge directions = columns of `U`)
lies in the unit `n`-cube `[0,1]^n`. -/
def CubeFits (m n : ℕ) (s : ℝ) : Prop :=
  ∃ c : Fin n → ℝ, ∃ U : Matrix (Fin n) (Fin m) ℝ, Uᵀ * U = 1 ∧
    ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      ∀ j, 0 ≤ c j + s * (U.mulVec x) j ∧ c j + s * (U.mulVec x) j ≤ 1

/-- Sufficiency: if every row of `U` has `ℓ¹`-norm at most `1/s`, the cube centred at
`(1/2,…,1/2)` fits. -/
theorem cubeFits_of_rowSum {m n : ℕ} {s : ℝ} (hs : 0 ≤ s) (U : Matrix (Fin n) (Fin m) ℝ)
    (hU : Uᵀ * U = 1) (hrow : ∀ j, s * ∑ i, |U j i| ≤ 1) : CubeFits m n s := by
  refine ⟨fun j => 1/2 - s/2 * ∑ i, U j i, U, hU, ?_⟩
  intro x hx j
  have key : (1/2 - s/2 * ∑ i, U j i) + s * (U.mulVec x) j
      = 1/2 + s * ∑ i, U j i * (x i - 1/2) := by
    have : ∑ i, U j i * (x i - 1/2) = (∑ i, U j i * x i) - (∑ i, U j i) * (1/2) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]
    simp only [Matrix.mulVec, dotProduct]
    ring
  have hb : |∑ i, U j i * (x i - 1/2)| ≤ (∑ i, |U j i|) / 2 := by
    calc |∑ i, U j i * (x i - 1/2)| ≤ ∑ i, |U j i * (x i - 1/2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |U j i| * (1/2) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith [(hx i).1, (hx i).2]
      _ = (∑ i, |U j i|) / 2 := by rw [← Finset.sum_mul]; ring
  have h1 := hrow j
  have h2 : |s * ∑ i, U j i * (x i - 1/2)| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg hs]
    calc s * |∑ i, U j i * (x i - 1/2)| ≤ s * ((∑ i, |U j i|) / 2) :=
          mul_le_mul_of_nonneg_left hb hs
      _ ≤ 1/2 := by linarith
  rw [key]
  rw [abs_le] at h2
  constructor <;> linarith [h2.1, h2.2]

/-- Necessity: if the cube fits, then every row of `U` has `ℓ¹`-norm at most `1/s`. -/
theorem rowSum_of_fits {m n : ℕ} {s : ℝ} (c : Fin n → ℝ) (U : Matrix (Fin n) (Fin m) ℝ)
    (h : ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      ∀ j, 0 ≤ c j + s * (U.mulVec x) j ∧ c j + s * (U.mulVec x) j ≤ 1) (j : Fin n) :
    s * ∑ i, |U j i| ≤ 1 := by
  set xp : Fin m → ℝ := fun i => if 0 ≤ U j i then 1 else 0 with hxp
  set xm : Fin m → ℝ := fun i => if 0 ≤ U j i then 0 else 1 with hxm
  have hxp01 : ∀ i, 0 ≤ xp i ∧ xp i ≤ 1 := by
    intro i; simp only [hxp]; split_ifs <;> norm_num
  have hxm01 : ∀ i, 0 ≤ xm i ∧ xm i ≤ 1 := by
    intro i; simp only [hxm]; split_ifs <;> norm_num
  have hdiff : (U.mulVec xp) j - (U.mulVec xm) j = ∑ i, |U j i| := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hxp, hxm]
    split_ifs with hu
    · rw [abs_of_nonneg hu]; ring
    · rw [abs_of_neg (lt_of_not_ge hu)]; ring
  have h1 := (h xp hxp01 j).2
  have h2 := (h xm hxm01 j).1
  rw [← hdiff]
  linarith

/-- Exact reformulation: for `s ≥ 0`, an `m`-cube of edge `s` fits in `[0,1]^n` iff there is
`U` with orthonormal columns all of whose rows have `ℓ¹`-norm at most `1/s`. Hence
`f(m,n) = 1 / min_{UᵀU=1} max_j ‖row_j U‖₁`. -/
theorem cubeFits_iff {m n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    CubeFits m n s ↔
      ∃ U : Matrix (Fin n) (Fin m) ℝ, Uᵀ * U = 1 ∧ ∀ j, s * ∑ i, |U j i| ≤ 1 := by
  constructor
  · rintro ⟨c, U, hU, h⟩
    exact ⟨U, hU, rowSum_of_fits c U h⟩
  · rintro ⟨U, hU, hrow⟩
    exact cubeFits_of_rowSum hs U hU hrow

end CubeInCube
