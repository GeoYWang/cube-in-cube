import CubeInCube.HubStar

/-!
# Exact values on the hub-star family

For `p ≥ 3`, `q ≥ 1`, `k ≥ 1`

  `f(kp, k((q+1)p - 1))² = q + (p-1)/(√p + √2)²`.

The case `p = 4`, `q = 1`, `k = 1` is `f(4,7) = 3/√2 - 1`.
-/

open Finset

namespace CubeInCube

/-! ### Upper bound -/

/-- If an `m`-cube of edge `S` fits in the unit `n`-cube and `S² ≥ q + θ`, then
`(q α + θ) m ≤ α n`. -/
theorem CubeFits.card_bound {m n q : ℕ} {S s τ : ℝ} (hq : 1 ≤ q) (hs0 : 0 < s)
    (hs1 : s ≤ 9 / 40) (hτ0 : 0 ≤ τ) (hτ : τ ^ 2 = 1 - 4 * s + 2 * s ^ 2) (hS0 : 0 ≤ S)
    (hS : (q : ℝ) + τ ^ 2 ≤ S ^ 2) (h : CubeFits m n S) :
    ((q : ℝ) * (1 - 2 * s) ^ 2 + τ ^ 2) * m ≤ (1 - 2 * s) ^ 2 * n := by
  obtain ⟨U, hU, hrow⟩ := (cubeFits_iff hS0).mp h
  set ρ := Real.sqrt ((q : ℝ) + τ ^ 2) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ * ρ = (q : ℝ) + τ ^ 2 := Real.mul_self_sqrt (by positivity)
  have hρS : ρ ≤ S := by
    rw [hρ]; exact Real.sqrt_le_iff.mpr ⟨hS0, hS⟩
  have hcol := Hub.hcol_of_le hs0 hs1 hτ0 hτ
  have key := Hub.potential hq hs0 (by linarith) hτ hcol m Empty
    (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin n))
    (fun i l => ρ * U l i) (fun _ c => c.elim) (fun c => c.elim) (by simp) ?_ ?_ ?_
  · simpa using key
  · intro i _ j _
    have h1 : (Matrix.transpose U * U) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by rw [hU]
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [Matrix.transpose_apply] at h1
    have h2 : ∑ l, ρ * U l i * (ρ * U l j) = ρ * ρ * ∑ l, U l i * U l j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [h2, h1, hρ2]
    split_ifs <;> simp
  · intro l _
    calc ∑ i, |ρ * U l i| = ρ * ∑ i, |U l i| := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_of_nonneg hρ0]
      _ ≤ S * ∑ i, |U l i| :=
          mul_le_mul_of_nonneg_right hρS (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      _ ≤ 1 := hrow l
  · intro c; exact c.elim

/-- **Upper bound.** If `n/m ≤ q + θ/α` then every `m`-cube in the unit `n`-cube has squared
edge length at most `q + θ`, where `θ = 1 - 4s + 2s²` and `α = (1-2s)²`. -/
theorem CubeFits.sq_le {m n q : ℕ} {S s : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hs0 : 0 < s)
    (hs1 : s ≤ 9 / 40) (hS0 : 0 ≤ S)
    (hn : (1 - 2 * s) ^ 2 * n ≤ ((q : ℝ) * (1 - 2 * s) ^ 2 + (1 - 4 * s + 2 * s ^ 2)) * m)
    (h : CubeFits m n S) : S ^ 2 ≤ q + (1 - 4 * s + 2 * s ^ 2) := by
  by_contra hcon
  rw [not_le] at hcon
  -- a slightly smaller parameter `s' < s`
  set d := S ^ 2 - ((q : ℝ) + (1 - 4 * s + 2 * s ^ 2)) with hd
  have hd0 : 0 < d := by linarith
  set s' := max (s - d / 4) (s / 2) with hs'
  have hs'0 : 0 < s' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs's : s' < s := max_lt (by linarith) (by linarith)
  have hs'd : s - d / 4 ≤ s' := le_max_left _ _
  have hθ' : 0 ≤ 1 - 4 * s' + 2 * s' ^ 2 := by nlinarith [sq_nonneg s']
  have hτ := Real.sq_sqrt hθ'
  have hS' : (q : ℝ) + Real.sqrt (1 - 4 * s' + 2 * s' ^ 2) ^ 2 ≤ S ^ 2 := by
    rw [hτ]
    nlinarith
  have key := CubeFits.card_bound hq hs'0 (by linarith) (Real.sqrt_nonneg _) hτ hS0 hS' h
  rw [hτ] at key
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- compare the two ratios
  have h1 : (1 - 2 * s) ^ 2 * (1 - 4 * s' + 2 * s' ^ 2) * m
      ≤ (1 - 2 * s') ^ 2 * (1 - 4 * s + 2 * s ^ 2) * m := by
    have h2 := mul_le_mul_of_nonneg_left key (sq_nonneg (1 - 2 * s))
    have h3 := mul_le_mul_of_nonneg_left hn (sq_nonneg (1 - 2 * s'))
    nlinarith
  have h4 : (1 - 2 * s) ^ 2 * (1 - 4 * s' + 2 * s' ^ 2)
      - (1 - 2 * s') ^ 2 * (1 - 4 * s + 2 * s ^ 2)
      = 2 * ((s - s') * (s + s' - 4 * s * s')) := by ring
  have h5 : 0 < (s - s') * (s + s' - 4 * s * s') := by
    apply mul_pos (by linarith)
    nlinarith [mul_pos hs0 hs'0]
  nlinarith

/-! ### Constructions -/

/-- Row form of the problem for arbitrary finite index types: rows pairwise orthogonal with
squared length `L`, columns of `ℓ¹`-norm at most `1`. -/
def Fit (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (L : ℝ) : Prop :=
  ∃ X : ι → κ → ℝ, (∀ i j, ∑ l, X i l * X j l = if i = j then L else 0) ∧
    ∀ l, ∑ i, |X i l| ≤ 1

section constructions
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem Fit.cubeFits {m n : ℕ} {S : ℝ} (hS : 0 < S) (hm : Fintype.card ι = m)
    (hn : Fintype.card κ = n) (h : Fit ι κ (S ^ 2)) : CubeFits m n S := by
  obtain ⟨X, hX, hc⟩ := h
  let e₁ : ι ≃ Fin m := Fintype.equivFinOfCardEq hm
  let e₂ : κ ≃ Fin n := Fintype.equivFinOfCardEq hn
  refine cubeFits_of_rowSum hS.le
    (Matrix.of fun l i => X (e₁.symm i) (e₂.symm l) / S) ?_ ?_
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h1 : ∑ l, X (e₁.symm i) (e₂.symm l) / S * (X (e₁.symm j) (e₂.symm l) / S)
        = (∑ l, X (e₁.symm i) l * X (e₁.symm j) l) / S ^ 2 := by
      rw [Finset.sum_div, ← Equiv.sum_comp e₂.symm]
      exact Finset.sum_congr rfl fun _ _ => by field_simp
    rw [h1, hX]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      field_simp
    · have : e₁.symm i ≠ e₁.symm j := fun h => hij (e₁.symm.injective h)
      simp [hij, this]
  · intro l
    simp only [Matrix.of_apply]
    have h1 : ∑ i, |X (e₁.symm i) (e₂.symm l) / S| = (∑ i, |X i (e₂.symm l)|) / S := by
      rw [Finset.sum_div, ← Equiv.sum_comp e₁.symm]
      exact Finset.sum_congr rfl fun _ _ => by rw [abs_div, abs_of_pos hS]
    rw [h1]
    calc S * ((∑ i, |X i (e₂.symm l)|) / S) = ∑ i, |X i (e₂.symm l)| := by field_simp
      _ ≤ 1 := hc _

/-- `k` diagonal copies. -/
theorem Fit.copies {L : ℝ} (k : ℕ) (h : Fit ι κ L) : Fit (Fin k × ι) (Fin k × κ) L := by
  obtain ⟨X, hX, hc⟩ := h
  refine ⟨fun i l => if i.1 = l.1 then X i.2 l.2 else 0, ?_, ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩
    rw [Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp [hX]
      · intro c _ hc'; simp [Ne.symm hc']
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · have : (a, i) ≠ (b, j) := fun h' => hab (congrArg Prod.fst h')
      rw [ite_eq_right this]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun l _ => ?_
      by_cases h1 : a = c
      · have : b ≠ c := fun h2 => hab (h1.trans h2.symm)
        simp [this]
      · simp [h1]
  · rintro ⟨b, l⟩
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simpa using hc l
    · intro c _ hc'; simp [hc']
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-- Adding `r` identity blocks raises the squared length by `r`. -/
theorem Fit.addUnits {L : ℝ} (r : ℕ) (h : Fit ι κ L) : Fit ι (κ ⊕ (Fin r × ι)) (L + r) := by
  obtain ⟨X, hX, hc⟩ := h
  refine ⟨fun i => Sum.elim (X i) (fun c => if i = c.2 then 1 else 0), ?_, ?_⟩
  · intro i j
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hX, Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · rintro (l | c)
    · simpa using hc l
    · simp only [Sum.elim_inr]
      rw [Finset.sum_eq_single c.2]
      · simp
      · intro b _ hb; simp [hb]
      · intro h'; exact absurd (Finset.mem_univ _) h'

/-- The hub-star matrix with one hub row and `r` leaf rows. -/
def hubX (r : ℕ) (s : ℝ) : Option (Fin r) → Option (Fin r × Bool) → ℝ
  | none, none => 1
  | none, some (_, b) => if b then s else -s
  | some _, none => 0
  | some a, some (a', _) => if a = a' then 1 - s else 0

theorem fit_hub (r : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs : 1 - 4 * s + 2 * s ^ 2 = 2 * r * s ^ 2) :
    Fit (Option (Fin r)) (Option (Fin r × Bool)) (1 + (1 - 4 * s + 2 * s ^ 2)) := by
  refine ⟨hubX r s, ?_, ?_⟩
  · intro i j
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rcases i with _ | a <;> rcases j with _ | b
    · simp only [hubX, ite_true]
      rw [hs]
      simp
      ring
    · simp [hubX, Finset.sum_add_distrib]
    · simp [hubX]
    · by_cases hab : a = b
      · subst hab
        simp only [hubX, ite_true]
        rw [Finset.sum_eq_single a]
        · simp; ring
        · intro c _ hc; simp [Ne.symm hc]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · have : (some a : Option (Fin r)) ≠ some b := fun h => hab (Option.some.inj h)
        rw [ite_eq_right this]
        simp only [hubX, zero_mul, zero_add]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases h1 : a = c
        · have : b ≠ c := fun h2 => hab (h1.trans h2.symm)
          simp [this]
        · simp [h1]
  · rintro (_ | ⟨a, b⟩)
    · rw [Fintype.sum_option]; simp [hubX]
    · rw [Fintype.sum_option, Finset.sum_eq_single a]
      · have h1 : |(1 : ℝ) - s| = 1 - s := abs_of_nonneg (by linarith)
        cases b <;> simp [hubX, h1, abs_of_nonneg hs0]
      · intro c _ hc; simp [hubX, hc]
      · intro h'; exact absurd (Finset.mem_univ _) h'

end constructions

/-! ### Exact values -/

/-- **Theorem (hub-star family).** For `p ≥ 3`, `q ≥ 1`, `k ≥ 1` the largest `kp`-dimensional
cube in the unit cube of dimension `k((q+1)p - 1)` has edge `√(q + (p-1)/(√p+√2)²)`. -/
theorem hubStar_isGreatest {p q k : ℕ} (hp : 3 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    IsGreatest {S : ℝ | 0 ≤ S ∧ CubeFits (k * p) (k * ((q + 1) * p - 1)) S}
      (Real.sqrt (q + ((p : ℝ) - 1) / (Real.sqrt p + Real.sqrt 2) ^ 2)) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set a := Real.sqrt p with ha
  set b := Real.sqrt 2 with hb
  have ha2 : a ^ 2 = p := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by norm_num)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb1 : (1.4142 : ℝ) < b := by
    rw [hb]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have ha1 : (1.7320 : ℝ) < a := by
    rw [ha]; exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  -- the parameter `s = 1/(2 + √(2p))`
  set s := 1 / (b * (a + b)) with hs
  have hD : 0 < b * (a + b) := by positivity
  have hsD : s * (b * (a + b)) = 1 := by rw [hs]; field_simp
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 9 / 40 := by
    rw [hs, div_le_div_iff₀ hD (by norm_num)]
    nlinarith
  have hroot : (2 * (p : ℝ) - 4) * s ^ 2 + 4 * s - 1 = 0 := by
    have h1 : (2 * (p : ℝ) - 4) * s ^ 2 + 4 * s - 1
        = (s * (b * (a + b)) - 1) * (s * (b * a - b ^ 2) + 1)
          + 4 * s - 2 * s * b ^ 2 + s ^ 2 * (2 * p - 4 - a ^ 2 * b ^ 2 + b ^ 4) := by ring
    have h2 : b ^ 4 = 4 := by
      have : b ^ 4 = (b ^ 2) ^ 2 := by ring
      rw [this, hb2]; norm_num
    rw [h1, hsD, ha2, h2, hb2]; ring
  have hθ : 1 - 4 * s + 2 * s ^ 2 = 2 * ((p : ℝ) - 1) * s ^ 2 := by linarith
  have hα : (1 - 2 * s) ^ 2 = 2 * p * s ^ 2 := by nlinarith
  have hval : ((p : ℝ) - 1) / (a + b) ^ 2 = 1 - 4 * s + 2 * s ^ 2 := by
    rw [hθ, hs]
    field_simp
    rw [hb2]
  rw [hval]
  have hθ0 : 0 ≤ 1 - 4 * s + 2 * s ^ 2 := by rw [hθ]; nlinarith [sq_nonneg s]
  have hL0 : (0 : ℝ) < q + (1 - 4 * s + 2 * s ^ 2) := by linarith
  constructor
  · refine ⟨Real.sqrt_nonneg _, ?_⟩
    have h1 : Fit (Option (Fin (p - 1))) (Option (Fin (p - 1) × Bool))
        (1 + (1 - 4 * s + 2 * s ^ 2)) := by
      apply fit_hub (p - 1) hs0.le (by linarith)
      rw [hθ, Nat.cast_sub (by omega)]
      simp
    have h2 := (h1.addUnits (q - 1)).copies k
    have h3 : 1 + (1 - 4 * s + 2 * s ^ 2) + ((q - 1 : ℕ) : ℝ)
        = Real.sqrt (q + (1 - 4 * s + 2 * s ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hL0.le, Nat.cast_sub hq]
      push_cast; ring
    rw [h3] at h2
    refine h2.cubeFits (Real.sqrt_pos.mpr hL0) ?_ ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      congr 1; omega
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sum,
        Fintype.card_bool]
      congr 1
      obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (q' + 1 + 1) * (p' + 1) - 1 = p' * 2 + 1 + q' * (p' + 1) := by
        have h5 : (q' + 1 + 1) * (p' + 1) = p' * 2 + 1 + q' * (p' + 1) + 1 := by ring
        omega
      omega
  · rintro S ⟨hS0, hS⟩
    have hm : 1 ≤ k * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hn : (1 - 2 * s) ^ 2 * ((k * ((q + 1) * p - 1) : ℕ) : ℝ)
        ≤ ((q : ℝ) * (1 - 2 * s) ^ 2 + (1 - 4 * s + 2 * s ^ 2)) * ((k * p : ℕ) : ℝ) := by
      have h1 : 1 ≤ (q + 1) * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [hθ, hα]
      push_cast [Nat.cast_sub h1]
      apply le_of_eq; ring
    have h1 := CubeFits.sq_le hq hm hs0 hs1 hS0 hn hS
    exact Real.le_sqrt_of_sq_le h1

/-- **Conjecture 7.1**: `f(4,7) = 3/√2 - 1`. -/
theorem f47 : IsGreatest {S : ℝ | 0 ≤ S ∧ CubeFits 4 7 S} (3 / Real.sqrt 2 - 1) := by
  have h := hubStar_isGreatest (p := 4) (q := 1) (k := 1) (by norm_num) le_rfl le_rfl
  have h1 : Real.sqrt (((1 : ℕ) : ℝ) + (((4 : ℕ) : ℝ) - 1)
      / (Real.sqrt ((4 : ℕ) : ℝ) + Real.sqrt 2) ^ 2) = 3 / Real.sqrt 2 - 1 := by
    have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [h4]
    have hb2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hb0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    set b := Real.sqrt 2 with hb
    have hb3 : b ≤ 3 := by nlinarith
    have h5 : 0 ≤ 3 / b - 1 := by
      rw [sub_nonneg, le_div_iff₀ hb0]; linarith
    rw [← Real.sqrt_sq h5]
    congr 1
    field_simp
    push_cast
    have hb4 : b ^ 3 = 2 * b := by
      have : b ^ 3 = b ^ 2 * b := by ring
      rw [this, hb2]
    have hb5 : b ^ 4 = 4 := by
      have : b ^ 4 = (b ^ 2) ^ 2 := by ring
      rw [this, hb2]; norm_num
    ring_nf
    rw [hb5, hb4, hb2]
    ring
  rw [h1] at h
  simpa using h

end CubeInCube
