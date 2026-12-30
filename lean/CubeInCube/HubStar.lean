import CubeInCube.Basic

/-!
# The hub-star upper bound

Let `0 < s ≤ 1/4`, `θ = 1 - 4s + 2s²`, `α = (1-2s)²` and assume `(1-√θ)/2 ≤ α`.
If the rows of a real `M × N` matrix are pairwise orthogonal with squared length `q + θ`
(`q ≥ 1` an integer) and every column has `ℓ¹`-norm at most `1`, then
`(q α + θ) M ≤ α N`.
-/

open Finset

namespace CubeInCube
namespace Hub

section aux
variable {κ : Type*}

/-- Inner product of two vectors after subtracting multiples of a third one. -/
lemma sum_mod (S : Finset κ) (a b x : κ → ℝ) (u v : ℝ) :
    ∑ l ∈ S, (a l - x l * u) * (b l - x l * v)
      = ∑ l ∈ S, a l * b l - v * ∑ l ∈ S, x l * a l - u * ∑ l ∈ S, x l * b l
        + u * v * ∑ l ∈ S, x l * x l := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma sum_split [DecidableEq κ] {K B : Finset κ} {k : κ} (hBK : B ⊆ K) (hkK : k ∈ K)
    (hkB : k ∉ B) (f : κ → ℝ) :
    ∑ l ∈ K, f l = ∑ l ∈ K \ insert k B, f l + f k + ∑ l ∈ B, f l := by
  rw [← Finset.sum_sdiff (Finset.insert_subset hkK hBK), Finset.sum_insert hkB]; ring

lemma sum_ite_mul_ite [Fintype κ] [DecidableEq κ] (B : Finset κ) (f g : κ → ℝ) :
    ∑ c, (if c ∈ B then f c else 0) * (if c ∈ B then g c else 0) = ∑ c ∈ B, f c * g c := by
  rw [← Finset.sum_subset (Finset.subset_univ B)]
  · exact Finset.sum_congr rfl fun c hc => by simp [hc]
  · intro c _ hc; simp [hc]

lemma alg1 {h ak σ xk y y' p p' : ℝ} (hh : 0 < h) (hak : 0 ≤ ak) (hσ : σ * σ = 1)
    (hx : σ * xk = ak) :
    ((σ * y' - p' / h) / (h + ak)) * (xk * y + p) + ((σ * y - p / h) / (h + ak)) * (xk * y' + p')
      + ((σ * y - p / h) / (h + ak)) * ((σ * y' - p' / h) / (h + ak)) * (h ^ 2 - xk ^ 2)
      = y * y' - p * p' / h ^ 2 := by
  have h1 : h + ak ≠ 0 := by positivity
  have h2 : h ≠ 0 := hh.ne'
  rcases mul_self_eq_one_iff.mp hσ with rfl | rfl
  · obtain rfl : xk = ak := by linarith
    field_simp
    ring
  · obtain rfl : xk = -ak := by linarith
    field_simp
    ring

lemma alg2 {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    2 * (1 / (h * (h + r))) + (1 / (h * (h + r))) ^ 2 * (r ^ 2 - h ^ 2) = 1 / h ^ 2 := by
  have h1 : h + r ≠ 0 := by positivity
  have h2 : h ≠ 0 := hh.ne'
  field_simp
  ring

/-- The estimates for the `q` large entries `a c` of the pivot row. -/
lemma pivot_bounds {q : ℕ} {s τ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hτ : τ ^ 2 = 1 - 4 * s + 2 * s ^ 2) (B : Finset κ) (hB : B.card = q) (a : κ → ℝ)
    (ha0 : ∀ c ∈ B, 0 ≤ a c) (ha1 : ∀ c ∈ B, a c ≤ 1)
    (hsum : (q : ℝ) - 1 + (1 - s) ^ 2 ≤ ∑ c ∈ B, a c ^ 2) {h : ℝ} (hh0 : 0 ≤ h)
    (hh : h ^ 2 = q + τ ^ 2 - ∑ c ∈ B, a c ^ 2) :
    0 < h ∧
    (∑ c ∈ B, (1 - a c) ^ 2) * h ^ 2 + (∑ c ∈ B, a c * (1 - a c)) ^ 2 ≤ 2 * s ^ 2 * h ^ 2 ∧
    τ * h ≤ h ^ 2 - ∑ c ∈ B, a c * (1 - a c) := by
  set A1 := ∑ c ∈ B, (1 - a c) with hA1
  set C := ∑ c ∈ B, (1 - a c) ^ 2 with hC
  have hD : ∑ c ∈ B, a c * (1 - a c) = A1 - C := by
    rw [hA1, hC, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hcard : ∑ _c ∈ B, (1 : ℝ) = q := by simp [hB]
  have hS : ∑ c ∈ B, a c ^ 2 = q - 2 * A1 + C := by
    rw [← hcard, hA1, hC, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hA0 : 0 ≤ A1 := Finset.sum_nonneg fun c hc => by linarith [ha1 c hc]
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hCA : C ≤ A1 := Finset.sum_le_sum fun c hc => by nlinarith [ha0 c hc, ha1 c hc]
  have hCA2 : C ≤ A1 ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun c hc => by linarith [ha1 c hc]
  rw [hS] at hsum hh
  rw [hD]
  have hA1s : A1 ≤ s := by
    have h1 : A1 ≤ 2 * s - s ^ 2 := by nlinarith
    have h2 : A1 < 1 := by nlinarith
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have hh2 : h ^ 2 = τ ^ 2 + 2 * A1 - C := by linarith
  have hhpos : 0 < h := by
    rcases hh0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; rw [← h1] at hh2; nlinarith
  refine ⟨hhpos, ?_, ?_⟩
  · have key : 0 ≤ (s - A1) * (2 * s * τ ^ 2 + (1 + (1 - 2 * s) ^ 2) * A1) := by
      apply mul_nonneg (by linarith)
      have : 0 ≤ 2 * s * τ ^ 2 := by positivity
      have : 0 ≤ (1 + (1 - 2 * s) ^ 2) * A1 := by positivity
      linarith
    have key2 : 0 ≤ (1 - 2 * s) ^ 2 * (A1 ^ 2 - C) := by
      apply mul_nonneg (by positivity) (by linarith)
    rw [hh2]
    rw [hτ] at key ⊢
    nlinarith
  · have h3 : (τ * h) ^ 2 ≤ (τ ^ 2 + A1) ^ 2 := by
      have : (τ * h) ^ 2 = τ ^ 2 * (τ ^ 2 + 2 * A1 - C) := by rw [mul_pow, hh2]
      rw [this]
      nlinarith [sq_nonneg τ, sq_nonneg A1, mul_nonneg (sq_nonneg τ) hC0]
    have h4 : τ * h ≤ τ ^ 2 + A1 := by
      apply le_of_sq_le_sq h3
      positivity
    linarith

end aux

section elim
variable {ι κ w : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ] [Fintype w]

/-- Elimination of one row.  Row `i₀` has `q` entries (index set `B`) whose squares sum to at
least `q - 1 + t²`, and one more entry, in column `k`, of size at least `(1-√θ)/2`.  Deleting
this row costs `q + 1` unit columns and creates small columns of total weight at most `2s²`. -/
theorem eliminate {q : ℕ} {s τ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hτ : τ ^ 2 = 1 - 4 * s + 2 * s ^ 2)
    (I : Finset ι) (K : Finset κ) (A : ι → κ → ℝ) (W : ι → w → ℝ) (g : w → ℝ)
    (horth : ∀ i ∈ I, ∀ j ∈ I, ∑ l ∈ K, A i l * A j l + ∑ c, W i c * W j c
      = if i = j then (q : ℝ) + τ ^ 2 else 0)
    (hunit : ∀ l ∈ K, ∑ i ∈ I, |A i l| ≤ 1)
    (hsmall : ∀ c, ∑ i ∈ I, |W i c| ≤ g c)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {B : Finset κ} (hBK : B ⊆ K) (hBq : B.card = q)
    (hBsum : (q : ℝ) - 1 + (1 - s) ^ 2 ≤ ∑ l ∈ B, |A i₀ l| ^ 2)
    {k : κ} (hkK : k ∈ K) (hkB : k ∉ B) (hk : (1 - τ) / 2 ≤ |A i₀ k|) :
    ∃ (A' : ι → κ → ℝ) (W' : ι → w ⊕ κ → ℝ) (g' : w ⊕ κ → ℝ),
      (∀ i ∈ I.erase i₀, ∀ j ∈ I.erase i₀,
        ∑ l ∈ K \ insert k B, A' i l * A' j l + ∑ c, W' i c * W' j c
          = if i = j then (q : ℝ) + τ ^ 2 else 0) ∧
      (∀ l ∈ K \ insert k B, ∑ i ∈ I.erase i₀, |A' i l| ≤ 1) ∧
      (∀ c, ∑ i ∈ I.erase i₀, |W' i c| ≤ g' c) ∧
      ∑ c, g' c ^ 2 ≤ ∑ c, g c ^ 2 + 2 * s ^ 2 := by
  -- basic facts about the pivot row
  have hcol : ∀ l ∈ K, ∑ i ∈ I.erase i₀, |A i l| ≤ 1 - |A i₀ l| := by
    intro l hl
    have h1 := hunit l hl
    rw [← Finset.add_sum_erase I _ hi₀] at h1
    linarith
  have hcolW : ∀ c, ∑ i ∈ I.erase i₀, |W i c| ≤ g c - |W i₀ c| := by
    intro c
    have h1 := hsmall c
    rw [← Finset.add_sum_erase I _ hi₀] at h1
    linarith
  have hx1 : ∀ l ∈ K, |A i₀ l| ≤ 1 := by
    intro l hl
    have h1 := hcol l hl
    have h2 : 0 ≤ ∑ i ∈ I.erase i₀, |A i l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hBle : ∑ l ∈ B, |A i₀ l| ^ 2 ≤ q := by
    calc ∑ l ∈ B, |A i₀ l| ^ 2 ≤ ∑ _l ∈ B, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro l hl
          exact pow_le_one₀ (abs_nonneg _) (hx1 l (hBK hl))
      _ = q := by simp [hBq]
  set h := Real.sqrt (q + τ ^ 2 - ∑ l ∈ B, |A i₀ l| ^ 2) with hhdef
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh : h ^ 2 = q + τ ^ 2 - ∑ l ∈ B, |A i₀ l| ^ 2 := by
    rw [hhdef, Real.sq_sqrt]
    nlinarith [sq_nonneg τ]
  obtain ⟨hhpos, hV, hE⟩ := pivot_bounds hs0 hs1 hτ B hBq (fun c => |A i₀ c|)
    (fun c _ => abs_nonneg _) (fun c hc => hx1 c (hBK hc)) hBsum hh0 hh
  set D := ∑ c ∈ B, |A i₀ c| * (1 - |A i₀ c|) with hD
  set ak := |A i₀ k| with hak
  have hak0 : 0 ≤ ak := abs_nonneg _
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ σ * A i₀ k = ak := by
    rcases le_total 0 (A i₀ k) with h1 | h1
    · exact ⟨1, by norm_num, by rw [hak, abs_of_nonneg h1]; ring⟩
    · exact ⟨-1, by norm_num, by rw [hak, abs_of_nonpos h1]; ring⟩
  have hσabs : |σ| = 1 := by
    rcases mul_self_eq_one_iff.mp hσ with h1 | h1 <;> simp [h1]
  set r := Real.sqrt (q + τ ^ 2) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r ^ 2 = q + τ ^ 2 := by rw [hrdef, Real.sq_sqrt]; positivity
  set c0 := 1 / (h * (h + r)) with hc0
  have hc0pos : 0 ≤ c0 := by positivity
  have halg2 : 2 * c0 + c0 ^ 2 * (r ^ 2 - h ^ 2) = 1 / h ^ 2 := alg2 hhpos hr0
  have hBxx : ∑ c ∈ B, A i₀ c * A i₀ c = r ^ 2 - h ^ 2 := by
    rw [hr, hh]
    have : ∑ c ∈ B, A i₀ c * A i₀ c = ∑ l ∈ B, |A i₀ l| ^ 2 :=
      Finset.sum_congr rfl fun c _ => by rw [sq_abs]; ring
    rw [this]; ring
  set p : ι → ℝ := fun i => ∑ c ∈ B, A i₀ c * A i c with hp
  set v : ι → ℝ := fun i => (σ * A i k - p i / h) / (h + ak) with hv
  -- total size of the correction vector
  have hpsum : ∑ i ∈ I.erase i₀, |p i| ≤ D := by
    calc ∑ i ∈ I.erase i₀, |p i| ≤ ∑ i ∈ I.erase i₀, ∑ c ∈ B, |A i₀ c| * |A i c| := by
          apply Finset.sum_le_sum
          intro i _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun c _ => abs_mul _ _
      _ = ∑ c ∈ B, |A i₀ c| * ∑ i ∈ I.erase i₀, |A i c| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
      _ ≤ D := by
          apply Finset.sum_le_sum
          intro c hc
          exact mul_le_mul_of_nonneg_left (hcol c (hBK hc)) (abs_nonneg _)
  have hvsum : ∑ i ∈ I.erase i₀, |v i| ≤ 1 := by
    have h1 : ∀ i ∈ I.erase i₀, |v i| ≤ (|A i k| + |p i| / h) / (h + ak) := by
      intro i _
      simp only [hv]
      rw [abs_div, abs_of_pos (by positivity : 0 < h + ak)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc |σ * A i k - p i / h| ≤ |σ * A i k| + |p i / h| := abs_sub _ _
        _ = |A i k| + |p i| / h := by rw [abs_mul, hσabs, one_mul, abs_div, abs_of_pos hhpos]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div,
      div_le_one (by positivity)]
    have h2 := hcol k hkK
    have h3 : (∑ i ∈ I.erase i₀, |p i|) / h ≤ D / h :=
      div_le_div_of_nonneg_right hpsum hhpos.le
    have h4 : D / h ≤ h - τ := by
      rw [div_le_iff₀ hhpos]; nlinarith
    linarith
  refine ⟨fun i l => A i l - A i₀ l * v i,
    fun i => Sum.elim (fun c => W i c - W i₀ c * v i)
      (fun c => if c ∈ B then A i c - A i₀ c * (-(c0 * p i)) else 0),
    Sum.elim g (fun c => if c ∈ B then (1 - |A i₀ c|) - |A i₀ c| * (-(c0 * D)) else 0),
    ?_, ?_, ?_, ?_⟩
  · -- orthogonality
    intro i hi j hj
    have hiI := Finset.mem_of_mem_erase hi
    have hjI := Finset.mem_of_mem_erase hj
    have hi0 := Finset.ne_of_mem_erase hi
    have hj0 := Finset.ne_of_mem_erase hj
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_ite_mul_ite, sum_mod, sum_mod, sum_mod]
    have e1 := horth i hiI j hjI
    have e2 := horth i₀ hi₀ i hiI
    have e3 := horth i₀ hi₀ j hjI
    have e4 := horth i₀ hi₀ i₀ hi₀
    rw [ite_eq_right (Ne.symm hi0)] at e2
    rw [ite_eq_right (Ne.symm hj0)] at e3
    rw [ite_eq_left rfl] at e4
    rw [sum_split hBK hkK hkB] at e1 e2 e3 e4
    have a1 := alg1 (y := A i k) (y' := A j k) (p := p i) (p' := p j) hhpos hak0 hσ hσx
    have hpi : ∑ c ∈ B, A i₀ c * A i c = p i := rfl
    have hpj : ∑ c ∈ B, A i₀ c * A j c = p j := rfl
    have hvi : (σ * A i k - p i / h) / (h + ak) = v i := rfl
    have hvj : (σ * A j k - p j / h) / (h + ak) = v j := rfl
    rw [hvi, hvj] at a1
    rw [hpi] at e2 ⊢
    rw [hpj] at e3 ⊢
    rw [hBxx] at e4 ⊢
    rw [← hr] at e4
    linear_combination e1 - v j * e2 - v i * e3 + v i * v j * e4 + a1 + p i * p j * halg2
  · -- unit columns
    intro l hl
    have hlK : l ∈ K := (Finset.mem_sdiff.mp hl).1
    calc ∑ i ∈ I.erase i₀, |A i l - A i₀ l * v i|
        ≤ ∑ i ∈ I.erase i₀, (|A i l| + |A i₀ l| * |v i|) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← abs_mul]
          exact abs_sub _ _
      _ = ∑ i ∈ I.erase i₀, |A i l| + |A i₀ l| * ∑ i ∈ I.erase i₀, |v i| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (1 - |A i₀ l|) + |A i₀ l| * 1 :=
          add_le_add (hcol l hlK) (mul_le_mul_of_nonneg_left hvsum (abs_nonneg _))
      _ = 1 := by ring
  · -- small columns
    rintro (c | c)
    · simp only [Sum.elim_inl]
      calc ∑ i ∈ I.erase i₀, |W i c - W i₀ c * v i|
          ≤ ∑ i ∈ I.erase i₀, (|W i c| + |W i₀ c| * |v i|) := by
            apply Finset.sum_le_sum
            intro i _
            rw [← abs_mul]
            exact abs_sub _ _
        _ = ∑ i ∈ I.erase i₀, |W i c| + |W i₀ c| * ∑ i ∈ I.erase i₀, |v i| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (g c - |W i₀ c|) + |W i₀ c| * 1 :=
            add_le_add (hcolW c) (mul_le_mul_of_nonneg_left hvsum (abs_nonneg _))
        _ = g c := by ring
    · simp only [Sum.elim_inr]
      by_cases hc : c ∈ B
      · simp only [hc, ite_true]
        calc ∑ i ∈ I.erase i₀, |A i c - A i₀ c * (-(c0 * p i))|
            ≤ ∑ i ∈ I.erase i₀, (|A i c| + |A i₀ c| * (c0 * |p i|)) := by
              apply Finset.sum_le_sum
              intro i _
              have : |A i₀ c| * (c0 * |p i|) = |A i₀ c * (-(c0 * p i))| := by
                rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hc0pos]
              rw [this]
              exact abs_sub _ _
          _ = ∑ i ∈ I.erase i₀, |A i c| + |A i₀ c| * (c0 * ∑ i ∈ I.erase i₀, |p i|) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ (1 - |A i₀ c|) + |A i₀ c| * (c0 * D) :=
              add_le_add (hcol c (hBK hc)) (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpsum hc0pos) (abs_nonneg _))
          _ = (1 - |A i₀ c|) - |A i₀ c| * (-(c0 * D)) := by ring
      · simp [hc]
  · -- total weight of the small columns
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sq]
    rw [sum_ite_mul_ite, sum_mod]
    have hxx : ∑ c ∈ B, |A i₀ c| * |A i₀ c| = r ^ 2 - h ^ 2 := by
      rw [← hBxx]; exact Finset.sum_congr rfl fun c _ => abs_mul_abs_self _
    have hDD : ∑ c ∈ B, |A i₀ c| * (1 - |A i₀ c|) = D := rfl
    rw [hxx, hDD]
    have hV2 : ∑ c ∈ B, (1 - |A i₀ c|) * (1 - |A i₀ c|) + D ^ 2 / h ^ 2 ≤ 2 * s ^ 2 := by
      have h5 : ∑ c ∈ B, (1 - |A i₀ c|) * (1 - |A i₀ c|) = ∑ c ∈ B, (1 - |A i₀ c|) ^ 2 :=
        Finset.sum_congr rfl fun c _ => by ring
      rw [h5, ← sub_nonneg]
      have h6 : 2 * s ^ 2 - (∑ c ∈ B, (1 - |A i₀ c|) ^ 2 + D ^ 2 / h ^ 2)
          = (2 * s ^ 2 * h ^ 2 - ((∑ c ∈ B, (1 - |A i₀ c|) ^ 2) * h ^ 2 + D ^ 2)) / h ^ 2 := by
        field_simp
      rw [h6]
      exact div_nonneg (by linarith) (by positivity)
    have h7 : D ^ 2 / h ^ 2 = D ^ 2 * (2 * c0 + c0 ^ 2 * (r ^ 2 - h ^ 2)) := by
      rw [halg2]; ring
    rw [h7] at hV2
    nlinarith

end elim

section terminal
variable {ι κ w : Type} [DecidableEq ι] [DecidableEq κ] [Fintype w]

/-- Slope of the weight function below `t²`. -/
noncomputable def c₁ (s : ℝ) : ℝ := 2 * s / (1 - s)
/-- Slope of the weight function above `t²`. -/
noncomputable def c₂ (s : ℝ) : ℝ := 2 * (1 - s) / (2 - s)
/-- The piecewise linear weight function, with a kink at `t² = (1-s)²`. -/
noncomputable def om (s y : ℝ) : ℝ := c₁ s * y + (c₂ s - c₁ s) * max (y - (1 - s) ^ 2) 0

lemma c₁_mul {s : ℝ} (hs1 : s ≤ 1 / 4) : c₁ s * (1 - s) = 2 * s := by
  have : (1 - s) ≠ 0 := by linarith
  unfold c₁; field_simp

lemma c₂_mul {s : ℝ} (hs1 : s ≤ 1 / 4) : c₂ s * (2 - s) = 2 * (1 - s) := by
  have : (2 - s) ≠ 0 := by linarith
  unfold c₂; field_simp

lemma c₁_nonneg {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) : 0 ≤ c₁ s := by
  have : 0 < 1 - s := by linarith
  unfold c₁; positivity

lemma c₁_le_c₂ {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) : c₁ s ≤ c₂ s := by
  unfold c₁ c₂
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma om_nonneg {s y : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) (hy : 0 ≤ y) : 0 ≤ om s y := by
  unfold om
  have h1 := mul_nonneg (c₁_nonneg hs0 hs1) hy
  have h2 := mul_nonneg (sub_nonneg.mpr (c₁_le_c₂ hs0 hs1)) (le_max_right (y - (1 - s) ^ 2) 0)
  linarith

omit [DecidableEq κ] in
/-- Row inequality for rows that are not of pivot type. -/
lemma row_bound {q : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) (K : Finset κ)
    (y : κ → ℝ) (hy0 : ∀ l ∈ K, 0 ≤ y l) (hy1 : ∀ l ∈ K, y l ≤ 1)
    (hsum : ∑ l ∈ K, y l ≤ (q : ℝ) - 1 + 2 * (1 - s) ^ 2)
    (hT : (K.filter fun l => (1 - s) ^ 2 ≤ y l).card = q →
      ∑ l ∈ K.filter (fun l => (1 - s) ^ 2 ≤ y l), y l ≤ (q : ℝ) - 1 + (1 - s) ^ 2) :
    ∑ l ∈ K, om s (y l) ≤ 4 * s * (1 - s) * q := by
  set T := K.filter fun l => (1 - s) ^ 2 ≤ y l with hTdef
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht1 : 0 ≤ 1 - (1 - s) ^ 2 := by nlinarith
  have hM : ∑ l ∈ K, max (y l - (1 - s) ^ 2) 0 = ∑ l ∈ T, y l - T.card * (1 - s) ^ 2 := by
    have h1 : ∑ l ∈ T, y l - T.card * (1 - s) ^ 2 = ∑ l ∈ T, (y l - (1 - s) ^ 2) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [h1, hTdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h2
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have hTK : ∑ l ∈ T, y l ≤ ∑ l ∈ K, y l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l hl _ => hy0 l hl
  have hM2 : ∑ l ∈ T, y l - T.card * (1 - s) ^ 2 ≤ ((q : ℝ) - 1) * (1 - (1 - s) ^ 2) := by
    rcases lt_trichotomy T.card q with h1 | h1 | h1
    · have h2 : ∑ l ∈ T, y l ≤ T.card := by
        calc ∑ l ∈ T, y l ≤ ∑ _l ∈ T, (1 : ℝ) :=
              Finset.sum_le_sum fun l hl => hy1 l (Finset.filter_subset _ _ hl)
          _ = T.card := by simp
      have h3 : (T.card : ℝ) ≤ q - 1 := by
        have : (T.card : ℝ) + 1 ≤ q := by exact_mod_cast h1
        linarith
      nlinarith
    · have h2 := hT h1
      rw [h1]
      nlinarith
    · have h3 : (q : ℝ) + 1 ≤ T.card := by exact_mod_cast h1
      nlinarith [sq_nonneg (1 - s)]
  have hsplit : ∑ l ∈ K, om s (y l)
      = c₁ s * ∑ l ∈ K, y l + (c₂ s - c₁ s) * ∑ l ∈ K, max (y l - (1 - s) ^ 2) 0 := by
    simp only [om]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hsplit, hM]
  have k1 := mul_le_mul_of_nonneg_left hsum (c₁_nonneg hs0 hs1)
  have k2 := mul_le_mul_of_nonneg_left hM2 (sub_nonneg.mpr (c₁_le_c₂ hs0 hs1))
  have k3 := c₁_mul hs1
  have k4 := c₂_mul hs1
  have k5 : c₁ s * ((q : ℝ) - 1 + 2 * (1 - s) ^ 2)
      + (c₂ s - c₁ s) * (((q : ℝ) - 1) * (1 - (1 - s) ^ 2)) = 4 * s * (1 - s) * q := by
    linear_combination ((q : ℝ) + 1) * (1 - s) * k3 + ((q : ℝ) - 1) * s * k4
  linarith

set_option maxHeartbeats 1000000 in
/-- Column inequality: `x i` are the absolute values in one unit column, `P` is the set of
pivot-type rows. -/
lemma col_bound {s τ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hτ : τ ^ 2 = 1 - 4 * s + 2 * s ^ 2) (hcol : (1 - τ) / 2 ≤ (1 - 2 * s) ^ 2)
    (I P : Finset ι) (x : ι → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i ∈ I, x i ≤ 1)
    (hxP : ∀ i ∈ I, i ∈ P → x i ≤ (1 - τ) / 2) :
    ∑ i ∈ I, x i ^ 2 ≤ (1 - 2 * s) ^ 2 + ∑ i ∈ I \ P, om s (x i ^ 2) := by
  set e := (1 - τ) / 2 with he
  have hc1 := c₁_mul hs1
  have hc1n := c₁_nonneg hs0 hs1
  have hle1 : ∀ i ∈ I, x i ≤ 1 := fun i hi =>
    (Finset.single_le_sum (fun j _ => hx0 j) hi).trans hx
  have hrest : ∀ i₀ ∈ I, ∑ i ∈ I.erase i₀, x i ≤ 1 - x i₀ := by
    intro i₀ hi₀
    rw [← Finset.add_sum_erase I _ hi₀] at hx
    linarith
  by_cases h1 : ∃ i₀ ∈ I \ P, 1 - s ≤ x i₀
  · -- a large entry in an ordinary row
    obtain ⟨i₀, hi₀, hxt⟩ := h1
    have hi₀I : i₀ ∈ I := (Finset.mem_sdiff.mp hi₀).1
    have h2 : ∑ i ∈ I.erase i₀, x i ^ 2 ≤ (1 - x i₀) ^ 2 := by
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hx0 i).trans ?_
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hx0 i) (hrest i₀ hi₀I) 2
    have h3 : om s (x i₀ ^ 2) ≤ ∑ i ∈ I \ P, om s (x i ^ 2) :=
      Finset.single_le_sum (f := fun i => om s (x i ^ 2))
        (fun i _ => om_nonneg hs0 hs1 (sq_nonneg _)) hi₀
    rw [← Finset.add_sum_erase I _ hi₀I]
    have h4 : om s (x i₀ ^ 2) = c₁ s * (1 - s) ^ 2 + c₂ s * (x i₀ ^ 2 - (1 - s) ^ 2) := by
      unfold om
      rw [max_eq_left (by nlinarith)]
      ring
    have h5 : c₁ s * (1 - s) ^ 2 = 2 * s * (1 - s) := by
      linear_combination (1 - s) * hc1
    have h6 : x i₀ ^ 2 + (1 - x i₀) ^ 2
        ≤ (1 - 2 * s) ^ 2 + 2 * s * (1 - s) + c₂ s * (x i₀ ^ 2 - (1 - s) ^ 2) := by
      have h7 := c₂_mul hs1
      have h8 : 0 ≤ (x i₀ - (1 - s)) * (1 - x i₀) :=
        mul_nonneg (by linarith) (by linarith [hle1 i₀ hi₀I])
      have h9 : (2 - s) * ((1 - 2 * s) ^ 2 + 2 * s * (1 - s) + c₂ s * (x i₀ ^ 2 - (1 - s) ^ 2)
          - (x i₀ ^ 2 + (1 - x i₀) ^ 2)) = 2 * ((x i₀ - (1 - s)) * (1 - x i₀)) := by
        linear_combination (x i₀ ^ 2 - (1 - s) ^ 2) * h7
      have h10 : 0 < 2 - s := by linarith
      by_contra hcon
      rw [not_le] at hcon
      have : (2 - s) * ((1 - 2 * s) ^ 2 + 2 * s * (1 - s) + c₂ s * (x i₀ ^ 2 - (1 - s) ^ 2)
          - (x i₀ ^ 2 + (1 - x i₀) ^ 2)) < 0 := mul_neg_of_pos_of_neg h10 (by linarith)
      linarith
    linarith
  · -- all entries in ordinary rows are `< t`
    have h1' : ∀ i ∈ I \ P, x i < 1 - s := by
      intro i hi
      by_contra hcon
      exact h1 ⟨i, hi, not_lt.mp hcon⟩
    have hom : ∀ i ∈ I \ P, om s (x i ^ 2) = c₁ s * x i ^ 2 := by
      intro i hi
      unfold om
      rw [max_eq_right (by nlinarith [h1' i hi, hx0 i])]
      ring
    rw [Finset.sum_congr rfl hom]
    set c := 1 - c₁ s with hc
    have hct : c * (1 - s) = 1 - 3 * s := by rw [hc]; linear_combination -hc1
    have hcpos : 0 < c := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    have hc1le : c ≤ 1 := by rw [hc]; linarith
    have hchalf : c / 2 ≤ (1 - 2 * s) ^ 2 := by
      by_contra hcon
      rw [not_le] at hcon
      have h2 : 2 * (1 - s) * (1 - 2 * s) ^ 2 < 1 - 3 * s := by nlinarith
      nlinarith [mul_pos hs0 hs0, mul_nonneg hs0.le (sub_nonneg.mpr hs1),
        mul_nonneg (mul_nonneg hs0.le hs0.le) (sub_nonneg.mpr hs1)]
    set u : ι → ℝ := fun i => if i ∈ P then 1 else c with hu
    have hgoal : ∑ i ∈ I, x i ^ 2 - ∑ i ∈ I \ P, c₁ s * x i ^ 2 = ∑ i ∈ I, u i * x i ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun i => i ∈ P) (fun i => x i ^ 2),
        ← Finset.sum_filter_add_sum_filter_not I (fun i => i ∈ P) (fun i => u i * x i ^ 2)]
      have a1 : I \ P = I.filter fun i => ¬ i ∈ P := by
        ext i; simp
      have a2 : ∑ i ∈ I.filter (fun i => i ∈ P), u i * x i ^ 2
          = ∑ i ∈ I.filter (fun i => i ∈ P), x i ^ 2 :=
        Finset.sum_congr rfl fun i hi => by simp [hu, (Finset.mem_filter.mp hi).2]
      have a3 : ∑ i ∈ I.filter (fun i => ¬ i ∈ P), u i * x i ^ 2
          = ∑ i ∈ I.filter (fun i => ¬ i ∈ P), (x i ^ 2 - c₁ s * x i ^ 2) :=
        Finset.sum_congr rfl fun i hi => by
          simp only [hu, (Finset.mem_filter.mp hi).2, ite_false, hc]; ring
      rw [a1, a2, a3, Finset.sum_sub_distrib]
      ring
    suffices hmain : ∑ i ∈ I, u i * x i ^ 2 ≤ (1 - 2 * s) ^ 2 by linarith
    by_cases h2 : ∀ i ∈ I, u i * x i ≤ (1 - 2 * s) ^ 2
    · calc ∑ i ∈ I, u i * x i ^ 2 ≤ ∑ i ∈ I, (1 - 2 * s) ^ 2 * x i := by
            apply Finset.sum_le_sum
            intro i hi
            have := mul_le_mul_of_nonneg_right (h2 i hi) (hx0 i)
            nlinarith
        _ = (1 - 2 * s) ^ 2 * ∑ i ∈ I, x i := by rw [Finset.mul_sum]
        _ ≤ (1 - 2 * s) ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
        _ = (1 - 2 * s) ^ 2 := mul_one _
    · obtain ⟨i₀, hi₀, hbig⟩ : ∃ i₀ ∈ I, (1 - 2 * s) ^ 2 < u i₀ * x i₀ := by
        by_contra hcon
        exact h2 fun i hi => not_lt.mp fun h3 => hcon ⟨i, hi, h3⟩
      have hi₀P : i₀ ∉ P := by
        intro h3
        have h4 := hxP i₀ hi₀ h3
        simp only [hu, h3, ite_true, one_mul] at hbig
        linarith
      have hui₀ : u i₀ = c := by simp [hu, hi₀P]
      rw [hui₀] at hbig
      have hxt := h1' i₀ (Finset.mem_sdiff.mpr ⟨hi₀, hi₀P⟩)
      have hxhalf : 1 / 2 < x i₀ := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith
      have hr := hrest i₀ hi₀
      have hsmallx : ∀ i ∈ I.erase i₀, x i ≤ 1 - x i₀ := fun i hi =>
        (Finset.single_le_sum (fun j _ => hx0 j) hi).trans hr
      have hrn : 0 ≤ ∑ i ∈ I.erase i₀, x i := Finset.sum_nonneg fun i _ => hx0 i
      have hu1 : ∀ i, u i ≤ 1 := by
        intro i; simp only [hu]; split_ifs <;> linarith
      have hu0 : ∀ i, 0 ≤ u i := by
        intro i; simp only [hu]; split_ifs <;> linarith
      -- linear bound for the remaining entries
      have hlin : ∀ M : ℝ, 0 ≤ M → e ≤ M → c * (1 - x i₀) ≤ M →
          ∑ i ∈ I.erase i₀, u i * x i ^ 2 ≤ M * (1 - x i₀) := by
        intro M hM0 hM1 hM2
        calc ∑ i ∈ I.erase i₀, u i * x i ^ 2 ≤ ∑ i ∈ I.erase i₀, M * x i := by
              apply Finset.sum_le_sum
              intro i hi
              have h5 : u i * x i ≤ M := by
                by_cases h6 : i ∈ P
                · simp only [hu, h6, ite_true, one_mul]
                  exact (hxP i (Finset.mem_of_mem_erase hi) h6).trans hM1
                · simp only [hu, h6, ite_false]
                  exact (mul_le_mul_of_nonneg_left (hsmallx i hi) hcpos.le).trans hM2
              have := mul_le_mul_of_nonneg_right h5 (hx0 i)
              nlinarith
          _ = M * ∑ i ∈ I.erase i₀, x i := by rw [Finset.mul_sum]
          _ ≤ M * (1 - x i₀) := mul_le_mul_of_nonneg_left hr hM0
      rw [← Finset.add_sum_erase I _ hi₀, hui₀]
      have hal : c * (1 - s) ^ 2 + s ^ 2 = (1 - 2 * s) ^ 2 := by
        linear_combination (1 - s) * hct
      have he2 : (1 - 2 * s) * e ≤ 1 - 4 * s + 2 * s ^ 2 := by
        have h5 : (1 - 2 * s) * e ≤ (1 - 2 * s) * (1 - 2 * s) ^ 2 :=
          mul_le_mul_of_nonneg_left hcol (by linarith)
        have h6 : 1 - 4 * s + 2 * s ^ 2 - (1 - 2 * s) * (1 - 2 * s) ^ 2
            = 2 * (s * ((1 - 4 * s) * (1 - s))) := by ring
        have h7 : 0 ≤ s * ((1 - 4 * s) * (1 - s)) :=
          mul_nonneg hs0.le (mul_nonneg (by linarith) (by linarith))
        linarith
      have hes : s ≤ e := by
        have : τ ≤ 1 - 2 * s := by
          by_contra hcon
          rw [not_le] at hcon
          nlinarith
        rw [he]; linarith
      by_cases h3 : 1 - x i₀ ≤ e
      · -- the rest is at most `(1 - x)²`
        have h4 : ∑ i ∈ I.erase i₀, u i * x i ^ 2 ≤ (1 - x i₀) ^ 2 := by
          calc ∑ i ∈ I.erase i₀, u i * x i ^ 2 ≤ ∑ i ∈ I.erase i₀, x i ^ 2 := by
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_of_le_one_left (sq_nonneg _) (hu1 i)
            _ ≤ (∑ i ∈ I.erase i₀, x i) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hx0 i
            _ ≤ (1 - x i₀) ^ 2 := pow_le_pow_left₀ hrn hr 2
        have h5 : 2 ≤ (c + 1) * ((1 - s) + x i₀) := by
          have h6 : (1 - s) * ((c + 1) * ((1 - s) + x i₀) - 2)
              = 2 * ((1 - 2 * s) * ((1 - s) + x i₀) - (1 - s)) := by
            linear_combination ((1 - s) + x i₀) * hct
          have h7 : 0 ≤ (1 - 2 * s) * ((1 - s) + x i₀) - (1 - s) := by
            nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 1 - 2 * s)]
          by_contra hcon
          rw [not_le] at hcon
          have : (1 - s) * ((c + 1) * ((1 - s) + x i₀) - 2) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (by linarith)
          linarith
        have h8 : 0 ≤ ((1 - s) - x i₀) * ((c + 1) * ((1 - s) + x i₀) - 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      · rw [not_le] at h3
        rcases le_total (c * (1 - x i₀)) e with h4 | h4
        · have h5 := hlin e (by linarith) le_rfl h4
          have hE : c * (1 - e) ^ 2 + e ^ 2 ≤ (1 - 2 * s) ^ 2 := by
            have h6 : (1 - s) * ((1 - 2 * s) ^ 2 - (c * (1 - e) ^ 2 + e ^ 2))
                = 2 * ((e - s) * ((1 - 4 * s + 2 * s ^ 2) - (1 - 2 * s) * e)) := by
              linear_combination -(1 - e) ^ 2 * hct
            have h7 : 0 ≤ (e - s) * ((1 - 4 * s + 2 * s ^ 2) - (1 - 2 * s) * e) :=
              mul_nonneg (by linarith) (by linarith)
            by_contra hcon
            rw [not_le] at hcon
            have : (1 - s) * ((1 - 2 * s) ^ 2 - (c * (1 - e) ^ 2 + e ^ 2)) < 0 :=
              mul_neg_of_pos_of_neg (by linarith) (by linarith)
            linarith
          have h8 : 0 ≤ (1 - e - x i₀) * (c * x i₀ - e + c * (1 - e)) := by
            apply mul_nonneg (by linarith)
            have : 0 ≤ c * (1 - e) := mul_nonneg hcpos.le (by nlinarith)
            linarith
          nlinarith
        · have h5 := hlin (c * (1 - x i₀)) (by nlinarith) h4 le_rfl
          have h6 : 0 ≤ c * (((1 - s) - x i₀) * ((1 - s) + x i₀ - 1)) :=
            mul_nonneg hcpos.le (mul_nonneg (by linarith) (by linarith))
          have h7 : c * s ^ 2 ≤ s ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hc1le
          nlinarith

/-- The unit columns in which row `i` has an entry of absolute value at least `t = 1 - s`. -/
noncomputable def big (s : ℝ) (K : Finset κ) (A : ι → κ → ℝ) (i : ι) : Finset κ :=
  K.filter fun l => (1 - s) ^ 2 ≤ |A i l| ^ 2

/-- Row `i` is of pivot type. -/
def IsPivot (q : ℕ) (s : ℝ) (K : Finset κ) (A : ι → κ → ℝ) (i : ι) : Prop :=
  (big s K A i).card = q ∧ (q : ℝ) - 1 + (1 - s) ^ 2 ≤ ∑ l ∈ big s K A i, |A i l| ^ 2

open Classical in
/-- The count when no row can be eliminated any more. -/
theorem terminal {q : ℕ} (hq : 1 ≤ q) {s τ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hτ : τ ^ 2 = 1 - 4 * s + 2 * s ^ 2) (hcol : (1 - τ) / 2 ≤ (1 - 2 * s) ^ 2)
    (I : Finset ι) (K : Finset κ) (A : ι → κ → ℝ) (W : ι → w → ℝ) (g : w → ℝ)
    (horth : ∀ i ∈ I, ∀ j ∈ I, ∑ l ∈ K, A i l * A j l + ∑ c, W i c * W j c
      = if i = j then (q : ℝ) + τ ^ 2 else 0)
    (hunit : ∀ l ∈ K, ∑ i ∈ I, |A i l| ≤ 1)
    (hsmall : ∀ c, ∑ i ∈ I, |W i c| ≤ g c)
    (hno : ∀ i ∈ I, IsPivot q s K A i → ∀ k ∈ K, k ∉ big s K A i → |A i k| ≤ (1 - τ) / 2) :
    ((q : ℝ) * (1 - 2 * s) ^ 2 + τ ^ 2) * I.card
      ≤ (1 - 2 * s) ^ 2 * K.card + ∑ c, g c ^ 2 := by
  set P := I.filter fun i => IsPivot q s K A i with hP
  set U := P.biUnion fun i => big s K A i with hU
  have hst : 0 ≤ s * (1 - s) := mul_nonneg hs0.le (by linarith)
  -- trace
  have htrace : ((q : ℝ) + τ ^ 2) * I.card
      = ∑ l ∈ K, ∑ i ∈ I, |A i l| ^ 2 + ∑ c, ∑ i ∈ I, |W i c| ^ 2 := by
    have h1 : ∀ i ∈ I, ∑ l ∈ K, |A i l| ^ 2 + ∑ c, |W i c| ^ 2 = (q : ℝ) + τ ^ 2 := by
      intro i hi
      have h2 := horth i hi i hi
      rw [ite_eq_left rfl] at h2
      rw [← h2]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by rw [sq_abs]; ring
    calc ((q : ℝ) + τ ^ 2) * I.card = ∑ _i ∈ I, ((q : ℝ) + τ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ i ∈ I, (∑ l ∈ K, |A i l| ^ 2 + ∑ c, |W i c| ^ 2) :=
          Finset.sum_congr rfl fun i hi => (h1 i hi).symm
      _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_comm
          · exact Finset.sum_comm
  -- small columns
  have hW : ∑ c, ∑ i ∈ I, |W i c| ^ 2 ≤ ∑ c, g c ^ 2 := by
    apply Finset.sum_le_sum
    intro c _
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _).trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) (hsmall c) 2
  -- entries are at most one
  have hle1 : ∀ i ∈ I, ∀ l ∈ K, |A i l| ^ 2 ≤ 1 := by
    intro i hi l hl
    apply pow_le_one₀ (abs_nonneg _)
    exact (Finset.single_le_sum (f := fun i => |A i l|) (fun j _ => abs_nonneg _) hi).trans
      (hunit l hl)
  -- unit columns
  have hA : ∀ l ∈ K, ∑ i ∈ I, |A i l| ^ 2
      ≤ (1 - 2 * s) ^ 2 + (if l ∈ U then 4 * (s * (1 - s)) else 0)
        + ∑ i ∈ I \ P, om s (|A i l| ^ 2) := by
    intro l hl
    by_cases hlU : l ∈ U
    · have h1 : ∑ i ∈ I, |A i l| ^ 2 ≤ 1 := by
        refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _).trans ?_
        exact pow_le_one₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) (hunit l hl)
      have h2 : 0 ≤ ∑ i ∈ I \ P, om s (|A i l| ^ 2) :=
        Finset.sum_nonneg fun i _ => om_nonneg hs0 hs1 (sq_nonneg _)
      simp only [hlU, ite_true]
      nlinarith
    · simp only [hlU, ite_false, add_zero]
      apply col_bound hs0 hs1 hτ hcol I P (fun i => |A i l|) (fun i => abs_nonneg _) (hunit l hl)
      intro i hi hiP
      apply hno i hi (Finset.mem_filter.mp hiP).2 l hl
      intro hbig
      exact hlU (Finset.mem_biUnion.mpr ⟨i, hiP, hbig⟩)
  -- ordinary rows
  have hrow : ∀ i ∈ I \ P, ∑ l ∈ K, om s (|A i l| ^ 2) ≤ 4 * s * (1 - s) * q := by
    intro i hi
    have hiI := (Finset.mem_sdiff.mp hi).1
    have hiP := (Finset.mem_sdiff.mp hi).2
    apply row_bound hq hs0 hs1 K (fun l => |A i l| ^ 2) (fun l _ => sq_nonneg _)
      (fun l hl => hle1 i hiI l hl)
    · have h2 := horth i hiI i hiI
      rw [ite_eq_left rfl] at h2
      have h3 : ∑ l ∈ K, |A i l| ^ 2 = ∑ l ∈ K, A i l * A i l :=
        Finset.sum_congr rfl fun _ _ => by rw [sq_abs]; ring
      have h4 : 0 ≤ ∑ c, W i c * W i c := Finset.sum_nonneg fun c _ => mul_self_nonneg _
      rw [h3]
      nlinarith
    · intro hcard
      by_contra hcon
      rw [not_le] at hcon
      exact hiP (Finset.mem_filter.mpr ⟨hiI, hcard, hcon.le⟩)
  -- number of columns in `U`
  have hUcard : (U.card : ℝ) ≤ q * P.card := by
    have h1 : U.card ≤ ∑ i ∈ P, (big s K A i).card := Finset.card_biUnion_le
    have h2 : ∑ i ∈ P, (big s K A i).card = ∑ _i ∈ P, q :=
      Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.1
    rw [h2, Finset.sum_const, smul_eq_mul] at h1
    have h3 : (U.card : ℝ) ≤ P.card * q := by exact_mod_cast h1
    linarith
  have hsumU : ∑ l ∈ K, (if l ∈ U then 4 * (s * (1 - s)) else 0)
      ≤ 4 * (s * (1 - s)) * (q * P.card) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : ((K.filter fun l => l ∈ U).card : ℝ) ≤ U.card := by
      exact_mod_cast Finset.card_le_card fun l hl => (Finset.mem_filter.mp hl).2
    have h2 : ((K.filter fun l => l ∈ U).card : ℝ) ≤ q * P.card := h1.trans hUcard
    nlinarith
  have hsumR : ∑ l ∈ K, ∑ i ∈ I \ P, om s (|A i l| ^ 2)
      ≤ (I \ P).card * (4 * s * (1 - s) * q) := by
    rw [Finset.sum_comm]
    calc ∑ i ∈ I \ P, ∑ l ∈ K, om s (|A i l| ^ 2) ≤ ∑ _i ∈ I \ P, 4 * s * (1 - s) * q :=
          Finset.sum_le_sum hrow
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcardP : ((I \ P).card : ℝ) + P.card = I.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hsumA := Finset.sum_le_sum hA
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsumA
  have hfin : ((q : ℝ) + τ ^ 2) * I.card ≤ K.card * (1 - 2 * s) ^ 2
      + 4 * (s * (1 - s)) * q * I.card + ∑ c, g c ^ 2 := by
    rw [htrace, ← hcardP]
    nlinarith
  nlinarith

end terminal

section main
variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- **Potential inequality** for matrices with unit columns and small columns. -/
theorem potential {q : ℕ} (hq : 1 ≤ q) {s τ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4)
    (hτ : τ ^ 2 = 1 - 4 * s + 2 * s ^ 2) (hcol : (1 - τ) / 2 ≤ (1 - 2 * s) ^ 2) :
    ∀ (n : ℕ) (w : Type) [Fintype w] (I : Finset ι) (K : Finset κ) (A : ι → κ → ℝ)
      (W : ι → w → ℝ) (g : w → ℝ), I.card = n →
      (∀ i ∈ I, ∀ j ∈ I, ∑ l ∈ K, A i l * A j l + ∑ c, W i c * W j c
        = if i = j then (q : ℝ) + τ ^ 2 else 0) →
      (∀ l ∈ K, ∑ i ∈ I, |A i l| ≤ 1) → (∀ c, ∑ i ∈ I, |W i c| ≤ g c) →
      ((q : ℝ) * (1 - 2 * s) ^ 2 + τ ^ 2) * n ≤ (1 - 2 * s) ^ 2 * K.card + ∑ c, g c ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro w _ I K A W g _ _ _ _
    simp only [Nat.cast_zero, mul_zero]
    positivity
  | succ n ih =>
    intro w _ I K A W g hI horth hunit hsmall
    by_cases hE : ∃ i ∈ I, IsPivot q s K A i ∧
        ∃ k ∈ K, k ∉ big s K A i ∧ (1 - τ) / 2 ≤ |A i k|
    · obtain ⟨i₀, hi₀, ⟨hcard, hsum⟩, k, hkK, hkB, hk⟩ := hE
      have hBK : big s K A i₀ ⊆ K := Finset.filter_subset _ _
      obtain ⟨A', W', g', h1, h2, h3, h4⟩ := eliminate hs0 hs1 hτ I K A W g horth hunit hsmall
        hi₀ hBK hcard hsum hkK hkB hk
      have hI' : (I.erase i₀).card = n := by
        rw [Finset.card_erase_of_mem hi₀, hI]; simp
      have h5 := ih (w ⊕ κ) (I.erase i₀) (K \ insert k (big s K A i₀)) A' W' g' hI' h1 h2 h3
      have h6 : ((K \ insert k (big s K A i₀)).card : ℝ) + (q + 1) = K.card := by
        have h7 := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hkK hBK)
        rw [Finset.card_insert_of_notMem hkB, hcard] at h7
        exact_mod_cast h7
      rw [← h6]
      push_cast
      nlinarith
    · have h1 := terminal hq hs0 hs1 hτ hcol I K A W g horth hunit hsmall (by
        intro i hi hpiv k hkK hkB
        by_contra hcon
        rw [not_le] at hcon
        exact hE ⟨i, hi, hpiv, k, hkK, hkB, hcon.le⟩)
      rw [hI] at h1
      exact h1

end main

/-- The condition on the column constant holds for `s ≤ 9/40`. -/
lemma hcol_of_le {s τ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 9 / 40) (hτ0 : 0 ≤ τ)
    (hτ : τ ^ 2 = 1 - 4 * s + 2 * s ^ 2) : (1 - τ) / 2 ≤ (1 - 2 * s) ^ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : τ < 1 - 2 * (1 - 2 * s) ^ 2 := by linarith
  have h2 : τ ^ 2 < (1 - 2 * (1 - 2 * s) ^ 2) ^ 2 := by
    apply pow_lt_pow_left₀ h1 hτ0 (by norm_num)
  rw [hτ] at h2
  have h3 : (1 - 2 * (1 - 2 * s) ^ 2) ^ 2 - (1 - 4 * s + 2 * s ^ 2)
      = 2 * (s * (32 * s ^ 3 - 64 * s ^ 2 + 39 * s - 6)) := by ring
  have h4 : 32 * s ^ 3 - 64 * s ^ 2 + 39 * s - 6 < 0 := by nlinarith [mul_pos hs0 hs0]
  have h5 : s * (32 * s ^ 3 - 64 * s ^ 2 + 39 * s - 6) < 0 := mul_neg_of_pos_of_neg hs0 h4
  linarith

end Hub
end CubeInCube
