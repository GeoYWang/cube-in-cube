import CubeInCube.Basic

/-!
# `f(3,5) ≥ 2√2 − √3`: an explicit 3-cube of edge `2√2 − √3` in the unit 5-cube
-/

open Finset Matrix

namespace CubeInCube

/-- `a = (2√3 − √2)/10`. -/
noncomputable def a35 : ℝ := (2 * √3 - √2) / 10

/-- `b = 1/√2 + a`. -/
noncomputable def b35 : ℝ := √2 / 2 + a35

/-- The edge directions (columns) of the optimal 3-cube in the 5-cube
(`√2/2 = 1/√2`). -/
noncomputable def U35 : Matrix (Fin 5) (Fin 3) ℝ :=
  !![0, -(√2 / 2), a35;
     √2 / 2, 0, a35;
     0, -(√2 / 2), -a35;
     0, 0, b35;
     √2 / 2, 0, -a35]

lemma sqrt2_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma a35_pos : 0 < a35 := by
  unfold a35
  have h23 : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The quadratic equation `5a² + √2·a − 1/2 = 0`. -/
lemma a35_quad : 5 * a35 ^ 2 + √2 * a35 - 1 / 2 = 0 := by
  unfold a35
  linear_combination (1 / 5 : ℝ) * sqrt3_sq - (1 / 20 : ℝ) * sqrt2_sq

lemma U35_orthonormal : U35ᵀ * U35 = 1 := by
  have hq := a35_quad
  have h2 := sqrt2_sq
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [U35, b35, Matrix.mul_apply, Fin.sum_univ_five] <;>
    first
    | linear_combination h2 / 2
    | linear_combination hq + h2 / 4

/-- The common `ℓ¹`-norm of the rows: `g* = (2√2 + √3)/5 = 1/√2 + a`. -/
lemma g35_eq : √2 / 2 + a35 = (2 * √2 + √3) / 5 := by
  unfold a35; ring

/-- `(2√2 − √3)(2√2 + √3) = 5`. -/
lemma s35_mul : (2 * √2 - √3) * (2 * √2 + √3) = 5 := by
  linear_combination 4 * sqrt2_sq - sqrt3_sq

lemma s35_nonneg : 0 ≤ 2 * √2 - √3 := by
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg _
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg _
  nlinarith [sqrt2_sq, sqrt3_sq]

/-- Every row of `U35` has `ℓ¹`-norm `(2√2 + √3)/5`. -/
lemma U35_rowSum (j : Fin 5) : ∑ i, |U35 j i| = (2 * √2 + √3) / 5 := by
  have ha := a35_pos
  have h2 : 0 < √2 / 2 := by positivity
  have hb : 0 < b35 := by unfold b35; linarith
  rw [← g35_eq]
  fin_cases j <;>
    simp [U35, Fin.sum_univ_three, abs_of_pos ha, abs_of_pos h2, abs_of_pos hb]
  all_goals unfold b35; ring

/-- **Main theorem.** A 3-cube of edge `2√2 − √3` fits in the unit 5-cube,
i.e. `f(3,5) ≥ 2√2 − √3 ≈ 1.0964`. -/
theorem cubeFits_3_5 : CubeFits 3 5 (2 * √2 - √3) := by
  refine cubeFits_of_rowSum s35_nonneg U35 U35_orthonormal (fun j => ?_)
  rw [U35_rowSum j, mul_div_assoc', s35_mul]
  norm_num

end CubeInCube
