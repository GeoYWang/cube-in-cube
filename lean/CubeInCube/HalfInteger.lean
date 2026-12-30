import CubeInCube.HubStarExact

/-!
# The half-integer case

If the rows of an `M × N` matrix are pairwise orthogonal with squared length `q + θ`, every
column has `ℓ¹`-norm at most `1`, and `2s² ≤ θ ≤ 1 - 4s + 2s²`, then
`(q + θ + 2s(1-s)) M ≤ N`.

Consequences: `f(m,n)² ≤ q + ρ²/2` for `n/m = q + ρ`, `0 < ρ ≤ 1/2`, and
`f(2k, (2q+1)k)² = q + 1/8` for all `q, k ≥ 1`; in particular `f(4,6) = 3/(2√2)`.
-/

open Finset

namespace CubeInCube
namespace Half

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The polygon inequality: orthogonality of row `i` to the other rows, tested against the
signs in column `j`. -/
lemma polygon (X : ι → κ → ℝ) (horth : ∀ i h, i ≠ h → ∑ l, X i l * X h l = 0) (i : ι) (j : κ) :
    |X i j| * (∑ h, |X h j| - |X i j|)
      ≤ ∑ l ∈ Finset.univ.erase j, |X i l| * (∑ h, |X h l| - |X i l|) := by
  have hsum : ∀ l, ∑ h, |X h l| - |X i l| = ∑ h ∈ Finset.univ.erase i, |X h l| := by
    intro l
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring
  simp only [hsum]
  rw [Finset.mul_sum]
  calc ∑ h ∈ Finset.univ.erase i, |X i j| * |X h j|
      ≤ ∑ h ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j, |X i l| * |X h l| := by
        apply Finset.sum_le_sum
        intro h hh
        have h1 := horth i h (Finset.ne_of_mem_erase hh).symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at h1
        have h2 : X i j * X h j = -∑ l ∈ Finset.univ.erase j, X i l * X h l := by linarith
        rw [← abs_mul, h2, abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun _ _ => abs_mul _ _
    _ = ∑ l ∈ Finset.univ.erase j, |X i l| * ∑ h ∈ Finset.univ.erase i, |X h l| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

omit [DecidableEq κ] in
/-- Row inequality. `a l` are the absolute values of the entries of the row. -/
lemma row_ineq {q : ℕ} {s θ : ℝ} (hs0 : 0 < s) (_hs1 : s ≤ 1 / 2) (h1 : 2 * s ^ 2 ≤ θ)
    (h2 : θ ≤ 1 - 4 * s + 2 * s ^ 2) (a : κ → ℝ) (ha0 : ∀ l, 0 ≤ a l) (ha1 : ∀ l, a l ≤ 1)
    (hsq : ∑ l, a l ^ 2 = q + θ) (hno : ∀ l, a l < s ∨ 1 - s < a l) :
    2 * s * (1 - s) ≤ ∑ l, a l * (1 - a l) := by
  set P := Finset.univ.filter fun l => 1 - s < a l with hP
  set Q := Finset.univ.filter fun l => ¬ (1 - s < a l) with hQ
  have hsplit : ∀ f : κ → ℝ, ∑ l, f l = ∑ l ∈ P, f l + ∑ l ∈ Q, f l := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => 1 - s < a l) f).symm
  have hs2 : 0 < 1 - s := by linarith
  have hT0P : 0 ≤ ∑ l ∈ P, a l * (1 - a l) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (ha0 l) (by linarith [ha1 l])
  have hT0Q : 0 ≤ ∑ l ∈ Q, a l * (1 - a l) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (ha0 l) (by linarith [ha1 l])
  have hsq' := hsplit fun l => a l ^ 2
  simp only [hsq] at hsq'
  rw [hsplit]
  rcases Nat.lt_or_ge q P.card with h3 | h3
  · -- at least `q + 1` large entries
    have h4 : (q : ℝ) + 1 ≤ P.card := by exact_mod_cast h3
    have h5 : (1 - s) * ((P.card : ℝ) - ∑ l ∈ P, a l ^ 2)
        ≤ (2 - s) * ∑ l ∈ P, a l * (1 - a l) := by
      have h6 : (P.card : ℝ) - ∑ l ∈ P, a l ^ 2 = ∑ l ∈ P, (1 - a l ^ 2) := by
        rw [Finset.sum_sub_distrib]; simp
      rw [h6, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l hl
      have h7 := (Finset.mem_filter.mp hl).2
      have h8 : 0 ≤ (1 - a l) * (a l - (1 - s)) :=
        mul_nonneg (by linarith [ha1 l]) (by linarith)
      nlinarith
    have h9 : 0 ≤ ∑ l ∈ Q, a l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h10 : 2 * s * (2 - s) ≤ (P.card : ℝ) - ∑ l ∈ P, a l ^ 2 := by nlinarith
    have h11 : (1 - s) * (2 * s * (2 - s)) ≤ (2 - s) * ∑ l ∈ P, a l * (1 - a l) :=
      (mul_le_mul_of_nonneg_left h10 hs2.le).trans h5
    have h12 : 2 * s * (1 - s) ≤ ∑ l ∈ P, a l * (1 - a l) := by
      by_contra hcon
      rw [not_le] at hcon
      have := mul_lt_mul_of_pos_left hcon (by linarith : 0 < 2 - s)
      linarith
    linarith
  · -- at most `q` large entries
    have h4 : (P.card : ℝ) ≤ q := by exact_mod_cast h3
    have h5 : (1 - s) * ∑ l ∈ Q, a l ^ 2 ≤ s * ∑ l ∈ Q, a l * (1 - a l) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l hl
      have h6 := (Finset.mem_filter.mp hl).2
      have h7 : a l < s := (hno l).resolve_right h6
      nlinarith [ha0 l, mul_nonneg (ha0 l) (by linarith : 0 ≤ s - a l)]
    have h8 : ∑ l ∈ P, a l ^ 2 ≤ P.card := by
      calc ∑ l ∈ P, a l ^ 2 ≤ ∑ _l ∈ P, (1 : ℝ) :=
            Finset.sum_le_sum fun l _ => pow_le_one₀ (ha0 l) (ha1 l)
        _ = P.card := by simp
    have h9 : 2 * s ^ 2 ≤ ∑ l ∈ Q, a l ^ 2 := by linarith
    have h10 : (1 - s) * (2 * s ^ 2) ≤ s * ∑ l ∈ Q, a l * (1 - a l) :=
      (mul_le_mul_of_nonneg_left h9 hs2.le).trans h5
    have h11 : 2 * s * (1 - s) ≤ ∑ l ∈ Q, a l * (1 - a l) := by
      by_contra hcon
      rw [not_le] at hcon
      have := mul_lt_mul_of_pos_left hcon hs0
      nlinarith
    linarith

/-- **Counting inequality.** -/
theorem count {q : ℕ} {s θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (h1 : 2 * s ^ 2 ≤ θ)
    (h2 : θ ≤ 1 - 4 * s + 2 * s ^ 2) (X : ι → κ → ℝ)
    (horth : ∀ i h, ∑ l, X i l * X h l = if i = h then (q : ℝ) + θ else 0)
    (hcol : ∀ l, ∑ i, |X i l| ≤ 1) :
    ((q : ℝ) + θ + 2 * s * (1 - s)) * Fintype.card ι ≤ Fintype.card κ := by
  set S : κ → ℝ := fun l => ∑ i, |X i l| with hS
  have hx1 : ∀ i l, |X i l| ≤ 1 := fun i l =>
    (Finset.single_le_sum (f := fun i => |X i l|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (hcol l)
  have hsq : ∀ i, ∑ l, |X i l| ^ 2 = q + θ := by
    intro i
    have h3 := horth i i
    rw [ite_eq_left rfl] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun _ _ => by rw [sq_abs]; ring
  -- the row inequality with the column defects `1 - S l`
  have hrow : ∀ i, 2 * s * (1 - s) ≤ ∑ l, |X i l| * (1 - |X i l|) + ∑ l, |X i l| * (1 - S l) := by
    intro i
    have hdef : 0 ≤ ∑ l, |X i l| * (1 - S l) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (by linarith [hcol l])
    by_cases hj : ∃ j, s ≤ |X i j| ∧ |X i j| ≤ 1 - s
    · obtain ⟨j, hj1, hj2⟩ := hj
      have h3 := polygon X (fun i h hih => by rw [horth i h, ite_eq_right hih]) i j
      have h4 : ∑ l ∈ Finset.univ.erase j, |X i l| * (∑ h, |X h l| - |X i l|)
          ≤ ∑ l ∈ Finset.univ.erase j, |X i l| * (1 - |X i l|) :=
        Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (by linarith [hcol l]) (abs_nonneg _)
      have h5 : |X i j| * (1 - S j) ≤ ∑ l, |X i l| * (1 - S l) :=
        Finset.single_le_sum (f := fun l => |X i l| * (1 - S l))
          (fun l _ => mul_nonneg (abs_nonneg _) (by linarith [hcol l])) (Finset.mem_univ j)
      rw [← Finset.add_sum_erase Finset.univ (fun l => |X i l| * (1 - |X i l|))
        (Finset.mem_univ j)]
      have h6 : |X i j| * (∑ h, |X h j| - |X i j|)
          = |X i j| * (1 - |X i j|) - |X i j| * (1 - S j) := by rw [hS]; ring
      rw [h6] at h3
      have h7 : 0 ≤ (|X i j| - s) * ((1 - s) - |X i j|) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have h3 : ∀ l, |X i l| < s ∨ 1 - s < |X i l| := by
        intro l
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hj ⟨l, hcon⟩
      have := row_ineq hs0 hs1 h1 h2 (fun l => |X i l|) (fun _ => abs_nonneg _) (hx1 i) (hsq i) h3
      linarith
  -- summation
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have h3 : ∑ i, ∑ l, |X i l| * (1 - |X i l|) = ∑ l, S l - (q + θ) * Fintype.card ι := by
    have h4 : ∀ i, ∑ l, |X i l| * (1 - |X i l|) = ∑ l, |X i l| - (q + θ) := by
      intro i
      rw [← hsq i, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h4]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_comm]
    ring
  have h5 : ∑ i, ∑ l, |X i l| * (1 - S l) = ∑ l, S l * (1 - S l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_mul]
  have h6 : ∑ l, S l * (1 - S l) ≤ ∑ l, (1 - S l) := by
    apply Finset.sum_le_sum
    intro l _
    exact mul_le_of_le_one_left (by linarith [hcol l]) (hcol l)
  have h7 : ∑ l, (1 - S l) = Fintype.card κ - ∑ l, S l := by
    rw [Finset.sum_sub_distrib]; simp
  rw [h3, h5] at hsum
  nlinarith

end Half

/-- Counting inequality for cubes in cubes. -/
theorem CubeFits.half_bound {m n q : ℕ} {S s θ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (h1 : 2 * s ^ 2 ≤ θ) (h2 : θ ≤ 1 - 4 * s + 2 * s ^ 2) (hS0 : 0 ≤ S)
    (hS : (q : ℝ) + θ ≤ S ^ 2) (h : CubeFits m n S) :
    ((q : ℝ) + θ + 2 * s * (1 - s)) * m ≤ n := by
  obtain ⟨U, hU, hrow⟩ := (cubeFits_iff hS0).mp h
  have hθ : 0 ≤ θ := le_trans (by positivity) h1
  have hL : 0 ≤ (q : ℝ) + θ := add_nonneg (Nat.cast_nonneg _) hθ
  set ρ := Real.sqrt ((q : ℝ) + θ) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ * ρ = (q : ℝ) + θ := Real.mul_self_sqrt hL
  have hρS : ρ ≤ S := by
    rw [hρ]; exact Real.sqrt_le_iff.mpr ⟨hS0, hS⟩
  have key := Half.count (q := q) (ι := Fin m) (κ := Fin n) hs0 hs1 h1 h2 (fun i l => ρ * U l i) ?_ ?_
  · simpa using key
  · intro i j
    have h3 : (Matrix.transpose U * U) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by rw [hU]
    rw [Matrix.mul_apply, Matrix.one_apply] at h3
    simp only [Matrix.transpose_apply] at h3
    have h4 : ∑ l, ρ * U l i * (ρ * U l j) = ρ * ρ * ∑ l, U l i * U l j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h4, h3, hρ2]
    split_ifs <;> simp
  · intro l
    calc ∑ i, |ρ * U l i| = ρ * ∑ i, |U l i| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_of_nonneg hρ0]
      _ ≤ S * ∑ i, |U l i| :=
          mul_le_mul_of_nonneg_right hρS (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ 1 := hrow l

/-- **Upper bound for `ρ ≤ 1/2`**: if `n/m ≤ q + ρ` with `0 ≤ ρ ≤ 1/2` then
`S² ≤ q + ρ²/2`. -/
theorem CubeFits.sq_le_of_le_half {m n q : ℕ} {S ρ : ℝ} (hm : 1 ≤ m) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1 / 2) (hS0 : 0 ≤ S) (hn : (n : ℝ) ≤ (q + ρ) * m) (h : CubeFits m n S) :
    S ^ 2 ≤ q + ρ ^ 2 / 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set d := S ^ 2 - (q + ρ ^ 2 / 2) with hd
  have hd0 : 0 < d := by linarith
  rcases hρ1.lt_or_eq with hlt | heq
  · -- a slightly larger `ρ' ≤ 1/2`
    set ρ' := min (ρ + d) (1 / 2) with hρ'
    have h1 : ρ < ρ' := lt_min (by linarith) hlt
    have h2 : ρ' ≤ 1 / 2 := min_le_right _ _
    have h3 : ρ' ≤ ρ + d := min_le_left _ _
    have key := CubeFits.half_bound (q := q) (s := ρ' / 2) (θ := ρ' ^ 2 / 2) (by linarith)
      (by linarith) (by nlinarith) (by nlinarith) hS0 (by nlinarith) h
    have h4 : (q : ℝ) + ρ' ^ 2 / 2 + 2 * (ρ' / 2) * (1 - ρ' / 2) = q + ρ' := by ring
    rw [h4] at key
    nlinarith
  · -- `ρ = 1/2`: use a parameter `s < 1/4`
    set s := max (1 / 4 - d / 4) (1 / 8) with hs
    have h1 : s < 1 / 4 := max_lt (by linarith) (by norm_num)
    have h2 : 1 / 8 ≤ s := le_max_right _ _
    have h3 : 1 / 4 - d / 4 ≤ s := le_max_left _ _
    have key := CubeFits.half_bound (q := q) (s := s) (θ := 1 - 4 * s + 2 * s ^ 2)
      (by linarith) (by linarith) (by linarith) le_rfl hS0
      (by rw [heq] at hd; nlinarith) h
    have h4 : (q : ℝ) + (1 - 4 * s + 2 * s ^ 2) + 2 * s * (1 - s) = q + 1 - 2 * s := by ring
    rw [h4] at key
    nlinarith

/-- **Theorem (half-integers).** For `q, k ≥ 1` the largest `2k`-dimensional cube in the unit
cube of dimension `(2q+1)k` has edge `√(q + 1/8)`. -/
theorem half_isGreatest {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) :
    IsGreatest {S : ℝ | 0 ≤ S ∧ CubeFits (k * 2) (k * (2 * q + 1)) S}
      (Real.sqrt (q + 1 / 8)) := by
  have hL0 : (0 : ℝ) < q + 1 / 8 := by positivity
  constructor
  · refine ⟨Real.sqrt_nonneg _, ?_⟩
    have h1 : Fit (Option (Fin 1)) (Option (Fin 1 × Bool))
        (1 + (1 - 4 * (1 / 4 : ℝ) + 2 * (1 / 4) ^ 2)) :=
      fit_hub 1 (by norm_num) (by norm_num) (by norm_num)
    have h2 := (h1.addUnits (q - 1)).copies k
    have h3 : 1 + (1 - 4 * (1 / 4 : ℝ) + 2 * (1 / 4) ^ 2) + ((q - 1 : ℕ) : ℝ)
        = Real.sqrt (q + 1 / 8) ^ 2 := by
      rw [Real.sq_sqrt hL0.le, Nat.cast_sub hq]
      push_cast; ring
    rw [h3] at h2
    refine h2.cubeFits (Real.sqrt_pos.mpr hL0) ?_ ?_
    · simp
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sum,
        Fintype.card_bool]
      congr 1; omega
  · rintro S ⟨hS0, hS⟩
    have h1 := CubeFits.sq_le_of_le_half (q := q) (ρ := 1 / 2) (by omega) (by norm_num) le_rfl
      hS0 (by push_cast; apply le_of_eq; ring) hS
    apply Real.le_sqrt_of_sq_le
    linarith

/-- `f(4,6) = 3/(2√2)`. -/
theorem f46 : IsGreatest {S : ℝ | 0 ≤ S ∧ CubeFits 4 6 S} (3 / (2 * Real.sqrt 2)) := by
  have h := half_isGreatest (q := 1) (k := 2) le_rfl (by norm_num)
  have h1 : Real.sqrt (((1 : ℕ) : ℝ) + 1 / 8) = 3 / (2 * Real.sqrt 2) := by
    have hb2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hb0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h5 : 0 ≤ 3 / (2 * Real.sqrt 2) := by positivity
    rw [← Real.sqrt_sq h5]
    congr 1
    rw [div_pow, mul_pow, hb2]
    norm_num
  rw [h1] at h
  simpa using h

end CubeInCube
