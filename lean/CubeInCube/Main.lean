import CubeInCube.HalfInteger
import CubeInCube.F35

/-!
# Summary: the function `f(m,n)` and its values proved here

`f m n` is the largest edge length of an `m`-dimensional cube contained in the unit
`n`-cube.
-/

open Finset

namespace CubeInCube

/-- The largest edge of an `m`-cube in the unit `n`-cube. -/
noncomputable def f (m n : ℕ) : ℝ := sSup {S : ℝ | 0 ≤ S ∧ CubeFits m n S}

/-- Trace bound: `S² m ≤ n`. -/
theorem CubeFits.sq_mul_le {m n : ℕ} {S : ℝ} (hS0 : 0 ≤ S) (h : CubeFits m n S) :
    S ^ 2 * m ≤ n := by
  obtain ⟨U, hU, hrow⟩ := (cubeFits_iff hS0).mp h
  have h1 : ∀ i, ∑ l, U l i * U l i = 1 := by
    intro i
    have h2 : (Matrix.transpose U * U) i i = (1 : Matrix (Fin m) (Fin m) ℝ) i i := by rw [hU]
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
    simpa only [Matrix.transpose_apply] using h2
  have h3 : ∀ l, ∑ i, (S * |U l i|) ^ 2 ≤ 1 := by
    intro l
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => mul_nonneg hS0 (abs_nonneg _)).trans ?_
    rw [← Finset.mul_sum]
    exact pow_le_one₀ (mul_nonneg hS0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (hrow l)
  calc S ^ 2 * m = ∑ _i : Fin m, S ^ 2 * 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = ∑ i, ∑ l, (S * |U l i|) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← h1 i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [mul_pow, sq_abs]; ring
    _ = ∑ l, ∑ i, (S * |U l i|) ^ 2 := Finset.sum_comm
    _ ≤ ∑ _l : Fin n, (1 : ℝ) := Finset.sum_le_sum fun l _ => h3 l
    _ = n := by simp

/-- **Main theorem.** For all `p, q, k ≥ 1`, with `m = kp` and `n = k((q+1)p - 1)`,
the largest `m`-cube in the unit `n`-cube has edge `√(q + (p-1)/(√p+√2)²)`.
For `p = 1` this is `f(k, kq) = √q`, for `p = 2` it is `f(2k, (2q+1)k) = √(q + 1/8)`. -/
theorem main_isGreatest {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    IsGreatest {S : ℝ | 0 ≤ S ∧ CubeFits (k * p) (k * ((q + 1) * p - 1)) S}
      (Real.sqrt (q + ((p : ℝ) - 1) / (Real.sqrt p + Real.sqrt 2) ^ 2)) := by
  rcases Nat.lt_or_ge p 3 with h3 | h3
  · interval_cases p
    · -- `p = 1`
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      have h1 : Real.sqrt ((q : ℝ) + (((1 : ℕ) : ℝ) - 1) / (Real.sqrt ((1 : ℕ) : ℝ)
          + Real.sqrt 2) ^ 2) = Real.sqrt q := by
        congr 1; simp
      rw [h1]
      have h2 : (q + 1) * 1 - 1 = q := by omega
      rw [h2, mul_one]
      constructor
      · refine ⟨Real.sqrt_nonneg _, ?_⟩
        have h4 : Fit (Fin 1) (Fin 1) 1 := by
          refine ⟨fun _ _ => 1, ?_, ?_⟩
          · intro i j
            rw [Subsingleton.elim i j]; simp
          · intro l; simp
        have h5 := (h4.addUnits (q - 1)).copies k
        have h6 : (1 : ℝ) + ((q - 1 : ℕ) : ℝ) = Real.sqrt q ^ 2 := by
          rw [Real.sq_sqrt hq0.le, Nat.cast_sub hq]; push_cast; ring
        rw [h6] at h5
        refine h5.cubeFits (Real.sqrt_pos.mpr hq0) (by simp) ?_
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]
        congr 1; omega
      · rintro S ⟨hS0, hS⟩
        have h4 := hS.sq_mul_le hS0
        push_cast at h4
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
        apply Real.le_sqrt_of_sq_le
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
    · -- `p = 2`
      have h1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
      have h2 : (Real.sqrt ((2 : ℕ) : ℝ) + Real.sqrt 2) ^ 2 = 8 := by
        have h4 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        push_cast
        nlinarith
      rw [h1, h2]
      have h5 : (q + 1) * 2 - 1 = 2 * q + 1 := by omega
      rw [h5]
      exact half_isGreatest hq hk
  · exact hubStar_isGreatest h3 hq hk

/-- **Main theorem**, stated for the function `f`. -/
theorem f_main {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    f (k * p) (k * ((q + 1) * p - 1))
      = Real.sqrt (q + ((p : ℝ) - 1) / (Real.sqrt p + Real.sqrt 2) ^ 2) :=
  (main_isGreatest hp hq hk).csSup_eq

/-- Scale invariance `f(km,kn) = f(m,n)` whenever `n ≡ -1 (mod m)`. -/
theorem scale_invariance {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    f (k * p) (k * ((q + 1) * p - 1)) = f p ((q + 1) * p - 1) := by
  have h1 := f_main (k := 1) hp hq le_rfl
  rw [one_mul, one_mul] at h1
  rw [f_main hp hq hk, h1]

/-- `f(4,7) = 3/√2 - 1`. -/
theorem f_4_7 : f 4 7 = 3 / Real.sqrt 2 - 1 := f47.csSup_eq

/-- `f(4,6) = 3/(2√2)`. -/
theorem f_4_6 : f 4 6 = 3 / (2 * Real.sqrt 2) := f46.csSup_eq

/-- `f(3,5) = 2√2 - √3`. -/
theorem f_3_5 : f 3 5 = 2 * Real.sqrt 2 - Real.sqrt 3 := by
  have h := f_main (p := 3) (q := 1) (k := 1) (by norm_num) le_rfl le_rfl
  norm_num at h
  rw [h]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h20 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h30 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [← Real.sqrt_sq s35_nonneg]
  congr 1
  have h4 : (Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2) = 1 := by nlinarith
  have h5 : 2 / (Real.sqrt 3 + Real.sqrt 2) ^ 2 = 2 * (Real.sqrt 3 - Real.sqrt 2) ^ 2 := by
    rw [div_eq_iff (by positivity)]
    have h6 : 2 * (Real.sqrt 3 - Real.sqrt 2) ^ 2 * (Real.sqrt 3 + Real.sqrt 2) ^ 2
        = 2 * ((Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2)) ^ 2 := by ring
    rw [h6, h4]; norm_num
  rw [h5]
  nlinarith

end CubeInCube
