import CubeInCube.Main

/-!
# Eventual equality in `f(m,n+m)² ≥ f(m,n)² + 1`

Adding an identity block to an optimal matrix shows `f(m,n+m)² ≥ f(m,n)² + 1`. Shultz asked whether
equality always holds. Here it is proved that it holds whenever `n ≥ 25 m⁴`.

The proof replaces a long list of columns close to the same unit vector by a short one with the same
Gram matrix, up to an integer diagonal matrix. So an optimal matrix with many columns can be chosen
to contain every unit vector, and then an identity block can be removed.
-/

open Finset

namespace CubeInCube
namespace Shift

/-! ### Reduction of second moments -/

/-- Tangent line inequality for the square root. -/
lemma sqrt_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt a ≤ Real.sqrt b + (a - b) / (2 * Real.sqrt b) := by
  have hb' := Real.sqrt_pos.mpr hb
  have h1 := Real.mul_self_sqrt hb.le
  have h2 := Real.mul_self_sqrt ha
  rw [← sub_nonneg]
  have : Real.sqrt b + (a - b) / (2 * Real.sqrt b) - Real.sqrt a
      = (Real.sqrt a - Real.sqrt b) ^ 2 / (2 * Real.sqrt b) := by
    field_simp
    nlinarith
  rw [this]
  positivity

section moments
variable {B V : Type} [DecidableEq B] [Fintype V]

/-- A nonzero vector on `s` that is orthogonal to `|V|² + |V|` given ones and has a negative entry. -/
lemma exists_direction (s : Finset B) (a : B → V × V → ℝ) (b : B → V → ℝ)
    (hs : Fintype.card V * Fintype.card V + Fintype.card V < s.card) :
    ∃ ν : B → ℝ, (∃ l ∈ s, ν l < 0) ∧ (∀ u, ∑ l ∈ s, ν l * a l u = 0) ∧
      ∀ v, ∑ l ∈ s, ν l * b l v = 0 := by
  classical
  let φ : (s → ℝ) →ₗ[ℝ] ((V × V) ⊕ V → ℝ) :=
    { toFun := fun ν u => ∑ l : s, ν l * Sum.elim (a l) (b l) u
      map_add' := by
        intro x y; ext u
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x; ext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker φ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_coe]
    exact hs
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hx1 : ∀ u, ∑ l : s, x l * Sum.elim (a l) (b l) u = 0 := by
    intro u
    exact congrFun (LinearMap.mem_ker.mp hx) u
  -- a version of the statement for a function on `s`
  have main : ∀ z : s → ℝ, (∀ u, ∑ l : s, z l * Sum.elim (a l) (b l) u = 0) → (∃ l, z l < 0) →
      ∃ ν : B → ℝ, (∃ l ∈ s, ν l < 0) ∧ (∀ u, ∑ l ∈ s, ν l * a l u = 0) ∧
        ∀ v, ∑ l ∈ s, ν l * b l v = 0 := by
    intro z hz ⟨l₀, hl₀⟩
    refine ⟨fun l => if h : l ∈ s then z ⟨l, h⟩ else 0, ⟨l₀, l₀.2, by simpa using hl₀⟩, ?_, ?_⟩
    · intro u
      rw [← Finset.sum_coe_sort s]
      simpa using hz (Sum.inl u)
    · intro v
      rw [← Finset.sum_coe_sort s]
      simpa using hz (Sum.inr v)
  obtain ⟨l₁, hl₁⟩ := Function.ne_iff.mp hx0
  rcases lt_or_gt_of_ne hl₁ with h | h
  · exact main x hx1 ⟨l₁, h⟩
  · refine main (fun l => - x l) (fun u => ?_) ⟨l₁, by simpa using h⟩
    simp only [neg_mul, Finset.sum_neg_distrib, hx1 u, neg_zero]

/-- **Reduction lemma.** Nonnegative vectors `y l` can be replaced by nonnegative multiples of at
most `|V|² + |V|` of them, with the same second moments and no larger coordinate sums. -/
theorem moments [Fintype B] (y : B → V → ℝ) (hy : ∀ l v, 0 ≤ y l v) :
    ∃ (s : Finset B) (c : B → ℝ),
      s.card ≤ Fintype.card V * Fintype.card V + Fintype.card V ∧ (∀ l, 0 ≤ c l) ∧
      (∀ v w, ∑ l ∈ s, (c l * y l v) * (c l * y l w) = ∑ l, y l v * y l w) ∧
      ∀ v, ∑ l ∈ s, c l * y l v ≤ ∑ l, y l v := by
  classical
  -- induction on the size of the support
  have key : ∀ N : ℕ, ∀ (s : Finset B) (μ : B → ℝ), s.card ≤ N → (∀ l ∈ s, 0 < μ l) →
      (∀ v w, ∑ l ∈ s, μ l * (y l v * y l w) = ∑ l, y l v * y l w) →
      (∀ v, ∑ l ∈ s, Real.sqrt (μ l) * y l v ≤ ∑ l, y l v) →
      ∃ (s : Finset B) (μ : B → ℝ), s.card ≤ Fintype.card V * Fintype.card V + Fintype.card V ∧
        (∀ l ∈ s, 0 < μ l) ∧ (∀ v w, ∑ l ∈ s, μ l * (y l v * y l w) = ∑ l, y l v * y l w) ∧
        ∀ v, ∑ l ∈ s, Real.sqrt (μ l) * y l v ≤ ∑ l, y l v := by
    intro N
    induction N with
    | zero =>
      intro s μ hs h1 h2 h3
      exact ⟨s, μ, le_trans hs (Nat.zero_le _), h1, h2, h3⟩
    | succ N ih =>
      intro s μ hs h1 h2 h3
      by_cases hK : s.card ≤ Fintype.card V * Fintype.card V + Fintype.card V
      · exact ⟨s, μ, hK, h1, h2, h3⟩
      rw [not_le] at hK
      obtain ⟨ν, ⟨l₁, hl₁, hν₁⟩, hν2, hν3⟩ := exists_direction s
        (fun l u => y l u.1 * y l u.2) (fun l v => y l v / Real.sqrt (μ l)) hK
      -- the step length
      have hne : (s.filter fun l => ν l < 0).Nonempty :=
        ⟨l₁, Finset.mem_filter.mpr ⟨hl₁, hν₁⟩⟩
      obtain ⟨l₀, hl₀, hmin⟩ := Finset.exists_min_image _ (fun l => μ l / (- ν l)) hne
      rw [Finset.mem_filter] at hl₀
      set t := μ l₀ / (- ν l₀) with ht
      have hν0 : 0 < - ν l₀ := by linarith [hl₀.2]
      have ht0 : 0 < t := div_pos (h1 l₀ hl₀.1) hν0
      set μ' : B → ℝ := fun l => μ l + t * ν l with hμ'
      have hμ'0 : ∀ l ∈ s, 0 ≤ μ' l := by
        intro l hl
        simp only [hμ']
        rcases lt_or_ge (ν l) 0 with h | h
        · have h4 := hmin l (Finset.mem_filter.mpr ⟨hl, h⟩)
          have h5 : t * (- ν l) ≤ μ l := (le_div_iff₀ (by linarith)).mp h4
          linarith
        · have := mul_nonneg ht0.le h
          linarith [h1 l hl]
      have hl₀' : μ' l₀ = 0 := by
        simp only [hμ', ht]
        have : ν l₀ ≠ 0 := hl₀.2.ne
        field_simp
        ring
      set s' := s.filter fun l => 0 < μ' l with hs'
      have hsub : s' ⊆ s := Finset.filter_subset _ _
      have hl₀s : l₀ ∉ s' := by
        rw [hs', Finset.mem_filter]
        rintro ⟨_, h⟩
        rw [hl₀'] at h
        exact lt_irrefl _ h
      have hcard : s'.card < s.card :=
        Finset.card_lt_card ⟨hsub, fun h => hl₀s (h hl₀.1)⟩
      have hzero : ∀ l ∈ s, l ∉ s' → μ' l = 0 := by
        intro l hl hl'
        have h4 : ¬ 0 < μ' l := fun h => hl' (Finset.mem_filter.mpr ⟨hl, h⟩)
        exact le_antisymm (not_lt.mp h4) (hμ'0 l hl)
      refine ih s' μ' (by omega) (fun l hl => (Finset.mem_filter.mp hl).2) ?_ ?_
      · intro v w
        rw [Finset.sum_subset hsub (fun l hl hl' => by rw [hzero l hl hl', zero_mul]), ← h2 v w]
        have h4 := hν2 (v, w)
        simp only at h4
        have h5 : ∑ l ∈ s, μ' l * (y l v * y l w)
            = ∑ l ∈ s, μ l * (y l v * y l w) + t * ∑ l ∈ s, ν l * (y l v * y l w) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by simp only [hμ']; ring
        rw [h5, h4, mul_zero, add_zero]
      · intro v
        rw [Finset.sum_subset hsub
          (fun l hl hl' => by rw [hzero l hl hl', Real.sqrt_zero, zero_mul])]
        refine le_trans ?_ (h3 v)
        have h4 := hν3 v
        calc ∑ l ∈ s, Real.sqrt (μ' l) * y l v
            ≤ ∑ l ∈ s, (Real.sqrt (μ l) * y l v
                + t / 2 * (ν l * (y l v / Real.sqrt (μ l)))) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have h5 := sqrt_tangent (hμ'0 l hl) (h1 l hl)
              have h6 := mul_le_mul_of_nonneg_right h5 (hy l v)
              refine h6.trans (le_of_eq ?_)
              simp only [hμ']
              have := (Real.sqrt_pos.mpr (h1 l hl)).ne'
              field_simp
              ring
          _ = ∑ l ∈ s, Real.sqrt (μ l) * y l v := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, h4, mul_zero, add_zero]
  obtain ⟨s, μ, hs, h1, h2, h3⟩ := key _ Finset.univ (fun _ => 1) le_rfl (fun _ _ => one_pos)
    (fun v w => by simp) (fun v => by simp)
  refine ⟨s, fun l => Real.sqrt (μ l), hs, fun l => Real.sqrt_nonneg _, ?_, h3⟩
  intro v w
  rw [← h2 v w]
  refine Finset.sum_congr rfl fun l hl => ?_
  have := Real.mul_self_sqrt (h1 l hl).le
  linear_combination (y l v * y l w) * this

end moments

/-! ### The pair of columns that carries a given cross term -/

lemma exists_pair {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 2 / 5) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ a - b = κ ∧
      a * (1 - a) + b * (1 - b) = κ := by
  have hd : 0 ≤ (1 - κ) ^ 2 - 2 * κ ^ 2 := by nlinarith
  set r := Real.sqrt ((1 - κ) ^ 2 - 2 * κ ^ 2) with hr
  have hr2 : r * r = (1 - κ) ^ 2 - 2 * κ ^ 2 := Real.mul_self_sqrt hd
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 - κ := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨(1 - κ - r) / 2 + κ, (1 - κ - r) / 2, by linarith, by linarith, by linarith,
    by linarith, by ring, ?_⟩
  linear_combination (-1 / 2) * hr2

/-! ### Columns near a unit vector -/

section block
variable {m : ℕ}

/-- Directions at the unit vector `e i₀`: the vectors `± e h` with `h ≠ i₀`, and the zero vector. -/
abbrev Dir (i₀ : Fin m) : Type := Option ({h : Fin m // h ≠ i₀} × Bool)

/-- The vector belonging to a direction. -/
def dir (i₀ : Fin m) : Dir i₀ → Fin m → ℝ
  | none, _ => 0
  | some (h, b), i => if i = h.1 then (if b then 1 else -1) else 0

/-- The unit vector `e i₀`. -/
def e (i₀ i : Fin m) : ℝ := if i = i₀ then 1 else 0

/-- The convex combination of `e i₀` and the directions with weights `w`. -/
def col (i₀ : Fin m) (w : Dir i₀ → ℝ) (i : Fin m) : ℝ :=
  (1 - ∑ v, w v) * e i₀ i + ∑ v, w v * dir i₀ v i

lemma sum_abs_dir (i₀ : Fin m) (v : Dir i₀) : ∑ i, |dir i₀ v i| ≤ 1 := by
  rcases v with _ | ⟨h, b⟩
  · simp [dir]
  · have : ∀ i, |dir i₀ (some (h, b)) i| = if i = h.1 then 1 else 0 := by
      intro i
      simp only [dir]
      split_ifs <;> simp
    simp [this]

lemma sum_abs_e (i₀ : Fin m) : ∑ i, |e i₀ i| = 1 := by
  have : ∀ i, |e i₀ i| = if i = i₀ then 1 else 0 := by
    intro i; simp only [e]; split_ifs <;> simp
  simp [this]

lemma sum_abs_comb (i₀ : Fin m) (v : Dir i₀) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∑ i, |(1 - a) * e i₀ i + a * dir i₀ v i| ≤ 1 := by
  calc ∑ i, |(1 - a) * e i₀ i + a * dir i₀ v i|
      ≤ ∑ i, ((1 - a) * |e i₀ i| + a * |dir i₀ v i|) := by
        refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - a)]
    _ = (1 - a) + a * ∑ i, |dir i₀ v i| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_abs_e, mul_one]
    _ ≤ 1 := by nlinarith [sum_abs_dir i₀ v]

lemma sum_abs_col (i₀ : Fin m) (w : Dir i₀ → ℝ) (h0 : ∀ v, 0 ≤ w v) (h1 : ∑ v, w v ≤ 1) :
    ∑ i, |col i₀ w i| ≤ 1 := by
  calc ∑ i, |col i₀ w i|
      ≤ ∑ i, ((1 - ∑ v, w v) * |e i₀ i| + ∑ v, w v * |dir i₀ v i|) := by
        refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ∑ v, w v)]
        refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
        exact Finset.sum_congr rfl fun v _ => by rw [abs_mul, abs_of_nonneg (h0 v)]
    _ = (1 - ∑ v, w v) + ∑ v, w v * ∑ i, |dir i₀ v i| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_abs_e, mul_one, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ (1 - ∑ v, w v) + ∑ v, w v * 1 := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun v _ => ?_)
        exact mul_le_mul_of_nonneg_left (sum_abs_dir i₀ v) (h0 v)
    _ = 1 := by simp

/-- Coefficient of `w v` in the product of two entries of a column. -/
def D (i₀ : Fin m) (i j : Fin m) (v : Dir i₀) : ℝ :=
  -2 * (e i₀ i * e i₀ j) + (e i₀ i * dir i₀ v j + dir i₀ v i * e i₀ j)

/-- Coefficient of `w v * w u` in the product of two entries of a column. -/
def Q (i₀ : Fin m) (i j : Fin m) (v u : Dir i₀) : ℝ :=
  e i₀ i * e i₀ j - (e i₀ i * dir i₀ u j + dir i₀ u i * e i₀ j) + dir i₀ v i * dir i₀ u j

lemma col_mul_col (i₀ : Fin m) (w : Dir i₀ → ℝ) (i j : Fin m) :
    col i₀ w i * col i₀ w j
      = e i₀ i * e i₀ j + ∑ v, w v * D i₀ i j v + ∑ v, ∑ u, w v * w u * Q i₀ i j v u := by
  have h1 : ∑ v, w v * D i₀ i j v = -2 * (e i₀ i * e i₀ j) * (∑ v, w v)
      + (e i₀ i * ∑ v, w v * dir i₀ v j + (∑ v, w v * dir i₀ v i) * e i₀ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by simp only [D]; ring
  have h2 : ∑ v, ∑ u, w v * w u * Q i₀ i j v u
      = (∑ v, w v) * (∑ u, w u * (e i₀ i * e i₀ j - (e i₀ i * dir i₀ u j + dir i₀ u i * e i₀ j)))
        + (∑ v, w v * dir i₀ v i) * ∑ u, w u * dir i₀ u j := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by simp only [Q]; ring
  have h3 : ∑ u, w u * (e i₀ i * e i₀ j - (e i₀ i * dir i₀ u j + dir i₀ u i * e i₀ j))
      = (e i₀ i * e i₀ j) * (∑ u, w u)
        - (e i₀ i * ∑ u, w u * dir i₀ u j + (∑ u, w u * dir i₀ u i) * e i₀ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [h1, h2, h3]
  simp only [col]
  ring

lemma gram {B : Type} (i₀ : Fin m) (s : Finset B) (w : B → Dir i₀ → ℝ) (i j : Fin m) :
    ∑ l ∈ s, col i₀ (w l) i * col i₀ (w l) j
      = s.card * (e i₀ i * e i₀ j) + ∑ v, (∑ l ∈ s, w l v) * D i₀ i j v
        + ∑ v, ∑ u, (∑ l ∈ s, w l v * w l u) * Q i₀ i j v u := by
  simp only [col_mul_col, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul]
  congr 1
  · congr 1
    exact Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_comm

lemma pair_identity (i₀ : Fin m) (v : Dir i₀) {κ a b : ℝ} (h1 : a - b = κ)
    (h2 : a * (1 - a) + b * (1 - b) = κ) (i j : Fin m) :
    κ * D i₀ i j v
      = ((1 - a) * e i₀ i + a * dir i₀ v i) * ((1 - a) * e i₀ j + a * dir i₀ v j)
        + ((1 - (1 - b)) * e i₀ i + (1 - b) * dir i₀ v i)
          * ((1 - (1 - b)) * e i₀ j + (1 - b) * dir i₀ v j)
        - (e i₀ i * e i₀ j + dir i₀ v i * dir i₀ v j) := by
  subst h1
  simp only [D]
  linear_combination (e i₀ i * e i₀ j - (e i₀ i * dir i₀ v j + dir i₀ v i * e i₀ j)
    + dir i₀ v i * dir i₀ v j) * h2

lemma card_index (i₀ : Fin m) : Fintype.card ({h : Fin m // h ≠ i₀} × Bool) + 2 = 2 * m := by
  have h1 : Fintype.card {h : Fin m // h ≠ i₀} = m - 1 := by
    simp [Fintype.card_subtype_compl]
  have h2 : 0 < m := i₀.pos
  rw [Fintype.card_prod, h1, Fintype.card_bool]
  omega

lemma card_dir (i₀ : Fin m) : Fintype.card (Dir i₀) + 1 = 2 * m := by
  have := card_index i₀
  rw [Fintype.card_option]
  omega

lemma sum_dir_mul_dir (i₀ i j : Fin m) :
    ∑ v : {h : Fin m // h ≠ i₀} × Bool, dir i₀ (some v) i * dir i₀ (some v) j
      = if i = j then (if i = i₀ then 0 else 2) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h1 : ∀ h : {h : Fin m // h ≠ i₀},
      dir i₀ (some (h, true)) i * dir i₀ (some (h, true)) j
        + dir i₀ (some (h, false)) i * dir i₀ (some (h, false)) j
      = if i = h.1 then (if i = j then 2 else 0) else 0 := by
    intro h
    simp only [dir]
    by_cases hi : i = h.1
    · by_cases hj : j = h.1
      · have : i = j := hi.trans hj.symm
        simp [hi, hj]; norm_num
      · have : i ≠ j := fun h' => hj (h' ▸ hi)
        simp [hj, this]
    · simp [hi]
  rw [Finset.sum_congr rfl fun h _ => h1 h]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = i₀
    · subst hi
      simp only [ite_true]
      exact Finset.sum_eq_zero fun h _ => ite_eq_right fun h' => h.2 h'.symm
    · simp only [ite_true, hi, ite_false]
      rw [Finset.sum_eq_single (⟨i, hi⟩ : {h : Fin m // h ≠ i₀})]
      · simp
      · intro h _ hne
        exact ite_eq_right fun h' => hne (Subtype.ext h'.symm)
      · simp
  · simp [hij]

/-- **Replacement of a block.** Columns whose largest entry is in row `i₀`, with total distance at
most `2/5` from `e i₀`, can be replaced by at most `4m² + 2m - 4` columns and an integer
combination of unit vectors: the inner products of different rows and the number of columns do not
change, and no row gets shorter. -/
theorem block_replace (i₀ : Fin m) {B : Type} [Fintype B] [DecidableEq B] (x : B → Fin m → ℝ)
    (hx : ∀ l, ∑ i, |x l i| ≤ 1) (hx0 : ∀ l, 0 ≤ x l i₀) (hsum : ∑ l, (1 - x l i₀) ≤ 2 / 5) :
    ∃ (J : Type) (_ : Fintype J) (z : J → Fin m → ℝ) (p : Fin m → ℤ),
      Fintype.card J + 4 ≤ 4 * m ^ 2 + 2 * m ∧ (∀ l, ∑ i, |z l i| ≤ 1) ∧
      (∀ i j, i ≠ j → ∑ l, z l i * z l j = ∑ l, x l i * x l j) ∧
      (∀ i, ∑ l, x l i ^ 2 ≤ p i + ∑ l, z l i ^ 2) ∧
      (Fintype.card J : ℤ) + ∑ i, p i = Fintype.card B := by
  classical
  -- weights of the columns
  let y : B → Dir i₀ → ℝ := fun l v => match v with
    | none => 1 - ∑ i, |x l i|
    | some (h, b) => max ((if b then 1 else -1) * x l h.1) 0
  have hy0 : ∀ l v, 0 ≤ y l v := by
    intro l v
    rcases v with _ | ⟨h, b⟩
    · simp only [y]; linarith [hx l]
    · exact le_max_right _ _
  have hpm : ∀ r : ℝ, max (1 * r) 0 + max (-1 * r) 0 = |r| := by
    intro r
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hpm' : ∀ r : ℝ, max (1 * r) 0 - max (-1 * r) 0 = r := by
    intro r
    rcases le_total 0 r with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hsplit : ∀ g : Fin m → ℝ, ∑ i, g i = g i₀ + ∑ h : {h : Fin m // h ≠ i₀}, g h.1 :=
    fun g => Fintype.sum_eq_add_sum_subtype_ne g i₀
  have hyA : ∀ l, ∑ v, y l v = 1 - x l i₀ := by
    intro l
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [y, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, hpm]
    rw [hsplit fun i => |x l i|, abs_of_nonneg (hx0 l)]
    ring
  have hcol : ∀ l i, x l i = col i₀ (y l) i := by
    intro l i
    simp only [col, hyA l]
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [y, Fintype.sum_bool, dir, ite_true, Bool.false_eq_true, ite_false, mul_zero, zero_add]
    have h1 : ∀ h : {h : Fin m // h ≠ i₀},
        max (1 * x l h.1) 0 * (if i = h.1 then (1 : ℝ) else 0)
          + max (-1 * x l h.1) 0 * (if i = h.1 then (-1 : ℝ) else 0)
        = if i = h.1 then x l i else 0 := by
      intro h
      by_cases hi : i = h.1
      · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, hi]
        linarith [hpm' (x l h.1)]
      · simp [hi]
    rw [Finset.sum_congr rfl fun h _ => h1 h]
    by_cases hi : i = i₀
    · subst hi
      rw [Finset.sum_eq_zero fun h _ => ite_eq_right fun h' => h.2 h'.symm]
      simp [e]
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : {h : Fin m // h ≠ i₀})]
      · simp [e, hi]
      · intro h _ hne
        exact ite_eq_right fun h' => hne (Subtype.ext h'.symm)
      · simp
  -- reduction of the second moments
  obtain ⟨s, c, hs, hc0, hZ, hY⟩ := moments y hy0
  let w : B → Dir i₀ → ℝ := fun l v => c l * y l v
  have hw0 : ∀ l v, 0 ≤ w l v := fun l v => mul_nonneg (hc0 l) (hy0 l v)
  let κ : Dir i₀ → ℝ := fun v => ∑ l, y l v - ∑ l ∈ s, w l v
  have hκ0 : ∀ v, 0 ≤ κ v := fun v => sub_nonneg.mpr (hY v)
  have hYt : ∑ v, ∑ l, y l v ≤ 2 / 5 := by
    rw [Finset.sum_comm]
    simpa only [hyA] using hsum
  have hκ1 : ∀ v, κ v ≤ 2 / 5 := by
    intro v
    have h1 : ∑ l, y l v ≤ ∑ v, ∑ l, y l v :=
      Finset.single_le_sum (f := fun v => ∑ l, y l v)
        (fun v _ => Finset.sum_nonneg fun l _ => hy0 l v) (Finset.mem_univ v)
    have h2 : 0 ≤ ∑ l ∈ s, w l v := Finset.sum_nonneg fun l _ => hw0 l v
    simp only [κ]; linarith
  have hw1 : ∀ l ∈ s, ∑ v, w l v ≤ 1 := by
    intro l hl
    have h1 : ∑ v, w l v ≤ ∑ v, ∑ l ∈ s, w l v :=
      Finset.sum_le_sum fun v _ =>
        Finset.single_le_sum (f := fun l => w l v) (fun l _ => hw0 l v) hl
    have h2 : ∑ v, ∑ l ∈ s, w l v ≤ ∑ v, ∑ l, y l v := Finset.sum_le_sum fun v _ => hY v
    linarith
  choose a b ha0 ha1 hb0 hb1 hab1 hab2 using fun v => exists_pair (hκ0 v) (hκ1 v)
  -- the new columns
  let P : Type := ({h : Fin m // h ≠ i₀} × Bool) × Bool
  let z : s ⊕ P → Fin m → ℝ := Sum.elim (fun l => col i₀ (w l.1))
    (fun u i => if u.2 then (1 - a (some u.1)) * e i₀ i + a (some u.1) * dir i₀ (some u.1) i
      else (1 - (1 - b (some u.1))) * e i₀ i + (1 - b (some u.1)) * dir i₀ (some u.1) i)
  let p : Fin m → ℤ := fun i => if i = i₀ then (Fintype.card B : ℤ) - s.card - (2 * m - 2) else -2
  have hcH := card_index i₀
  have hcD := card_dir i₀
  -- the Gram identity
  have hG : ∀ i j, ∑ l, x l i * x l j = ∑ l, z l i * z l j
      + (((Fintype.card B : ℝ) - s.card - (2 * m - 2)) * (e i₀ i * e i₀ j)
        - (if i = j then (if i = i₀ then 0 else 2) else 0) - 2 * κ none * (e i₀ i * e i₀ j)) := by
    intro i j
    have h1 : ∑ l, x l i * x l j = ∑ l, col i₀ (y l) i * col i₀ (y l) j :=
      Finset.sum_congr rfl fun l _ => by rw [← hcol l i, ← hcol l j]
    have h2 := gram i₀ (Finset.univ : Finset B) y i j
    have h3 := gram i₀ s w i j
    have h4 : ∀ v u, ∑ l ∈ s, w l v * w l u = ∑ l, y l v * y l u := hZ
    have h5 : ∑ v, (∑ l, y l v) * D i₀ i j v
        = ∑ v, (∑ l ∈ s, w l v) * D i₀ i j v + ∑ v, κ v * D i₀ i j v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by simp only [κ]; ring
    have h6 : ∑ v, κ v * D i₀ i j v = -2 * κ none * (e i₀ i * e i₀ j)
        + ∑ v : {h : Fin m // h ≠ i₀} × Bool, κ (some v) * D i₀ i j (some v) := by
      rw [Fintype.sum_option]
      simp only [D, dir]; ring
    have h7 : ∑ l, z l i * z l j = ∑ l ∈ s, col i₀ (w l) i * col i₀ (w l) j
        + ∑ v : {h : Fin m // h ≠ i₀} × Bool, (κ (some v) * D i₀ i j (some v)
          + (e i₀ i * e i₀ j + dir i₀ (some v) i * dir i₀ (some v) j)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      congr 1
      · exact Finset.sum_coe_sort s fun l => col i₀ (w l) i * col i₀ (w l) j
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Fintype.sum_bool, pair_identity i₀ (some v) (hab1 (some v)) (hab2 (some v)) i j]
        simp only [z, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false]
        ring
    have h8 : ((Fintype.card ({h : Fin m // h ≠ i₀} × Bool) : ℕ) : ℝ) = 2 * m - 2 := by
      have : ((Fintype.card ({h : Fin m // h ≠ i₀} × Bool) + 2 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by
        rw [hcH]
      push_cast at this ⊢
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, h8, sum_dir_mul_dir] at h7
    simp only [h4] at h3
    rw [h1, h2, h5, h6, h7, h3, Finset.card_univ]
    ring
  refine ⟨s ⊕ P, inferInstance, z, p, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Fintype.card P = 2 * Fintype.card ({h : Fin m // h ≠ i₀} × Bool) := by
      simp only [P]; rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
    rw [Fintype.card_sum, Fintype.card_coe, h1]
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i₀.pos; omega⟩
    have hD : Fintype.card (Dir i₀) = 2 * k + 1 := by omega
    have hH : Fintype.card ({h : Fin m // h ≠ i₀} × Bool) = 2 * k := by omega
    rw [hD] at hs
    rw [hH, hk]
    nlinarith
  · rintro (l | ⟨v, t⟩)
    · exact sum_abs_col i₀ _ (hw0 l.1) (hw1 l.1 l.2)
    · cases t
      · simpa only [z, Sum.elim_inr, Bool.false_eq_true, ite_false] using
          sum_abs_comb i₀ (some v) (by linarith [hb1 (some v)]) (by linarith [hb0 (some v)])
      · simpa only [z, Sum.elim_inr, ite_true] using
          sum_abs_comb i₀ (some v) (ha0 (some v)) (ha1 (some v))
  · intro i j hij
    have h1 : e i₀ i * e i₀ j = 0 := by
      simp only [e]
      by_cases hi : i = i₀
      · have : j ≠ i₀ := fun h => hij (hi.trans h.symm)
        simp [this]
      · simp [hi]
    rw [hG i j, h1, ite_eq_right hij]; ring
  · intro i
    have h1 := hG i i
    simp only [← sq, ite_true] at h1
    rw [h1]
    by_cases hi : i = i₀
    · subst hi
      simp only [p, e, ite_true]
      push_cast
      nlinarith [hκ0 none]
    · simp only [p, e, hi, ite_false]
      push_cast
      linarith
  · have h1 : Fintype.card P = 2 * Fintype.card ({h : Fin m // h ≠ i₀} × Bool) := by
      simp only [P]; rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
    have h2 : ∑ i, p i = ((Fintype.card B : ℤ) - s.card - (2 * m - 2)) + (m - 1) * (-2) := by
      rw [Fintype.sum_eq_add_sum_subtype_ne p i₀]
      have h3 : ∀ h : {h : Fin m // h ≠ i₀}, p h.1 = -2 := fun h => ite_eq_right h.2
      rw [Finset.sum_congr rfl fun h _ => h3 h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h4 : (Fintype.card {h : Fin m // h ≠ i₀} : ℤ) = m - 1 := by
        rw [Fintype.card_prod, Fintype.card_bool] at hcH
        omega
      rw [h4]
      simp only [p, ite_true]
    rw [Fintype.card_sum, Fintype.card_coe, h1, h2]
    push_cast
    have h5 : (Fintype.card ({h : Fin m // h ≠ i₀} × Bool) : ℤ) = 2 * m - 2 := by omega
    rw [Fintype.card_prod] at h5
    push_cast at h5
    linarith

end block

/-! ### Pigeonhole -/

/-- If every one-coloured block of `k` elements has weight at least `δ`, then every set `S` has
weight at least `δ (|S| / k - number of colours)`. -/
lemma block_sum {ι τ : Type} [DecidableEq ι] [Fintype τ] [DecidableEq τ] (η : ι → ℝ) (c : ι → τ)
    {k : ℕ} (hk : 0 < k) {δ : ℝ} (hδ : 0 ≤ δ) (hη : ∀ l, 0 ≤ η l)
    (h : ∀ B : Finset ι, B.card = k → (∃ t, ∀ l ∈ B, c l = t) → δ ≤ ∑ l ∈ B, η l) :
    ∀ (N : ℕ) (S : Finset ι), S.card ≤ N →
      δ * ((S.card : ℝ) - Fintype.card τ * k) ≤ k * ∑ l ∈ S, η l := by
  intro N
  induction N with
  | zero =>
    intro S hS
    have h1 : (S.card : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp hS
    have h2 : 0 ≤ ∑ l ∈ S, η l := Finset.sum_nonneg fun l _ => hη l
    have h3 : (0 : ℝ) ≤ δ * (Fintype.card τ * k) := by positivity
    have h4 : (0 : ℝ) ≤ k * ∑ l ∈ S, η l := by positivity
    rw [h1]; linarith
  | succ N ih =>
    intro S hS
    rcases Nat.lt_or_ge (Fintype.card τ * k) S.card with hc | hc
    · obtain ⟨t, _, ht⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := S) (t := (Finset.univ : Finset τ)) (f := c) (n := k)
        (fun _ _ => Finset.mem_univ _) (by rwa [Finset.card_univ])
      obtain ⟨B, hBs, hBk⟩ := Finset.exists_subset_card_eq ht.le
      have hBS : B ⊆ S := hBs.trans (Finset.filter_subset _ _)
      have h1 := h B hBk ⟨t, fun l hl => (Finset.mem_filter.mp (hBs hl)).2⟩
      have h2 : (S \ B).card = S.card - k := by rw [Finset.card_sdiff_of_subset hBS, hBk]
      have h3 : k ≤ S.card := hBk ▸ Finset.card_le_card hBS
      have h4 := ih (S \ B) (by omega)
      rw [h2, Nat.cast_sub h3] at h4
      have h5 := Finset.sum_sdiff (f := η) hBS
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h6 := mul_le_mul_of_nonneg_left h1 hk'.le
      rw [← h5]
      linarith
    · have h1 : (S.card : ℝ) ≤ Fintype.card τ * k := by exact_mod_cast hc
      have h2 : 0 ≤ ∑ l ∈ S, η l := Finset.sum_nonneg fun l _ => hη l
      have h3 : δ * ((S.card : ℝ) - Fintype.card τ * k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hδ (by linarith)
      have h4 : (0 : ℝ) ≤ k * ∑ l ∈ S, η l := by positivity
      linarith

/-! ### Configurations with integer multiplicities of the unit vectors -/

/-- `N` columns of `ℓ¹`-norm at most `1` together with integer multiplicities `p i` of the unit
vectors, `T` columns in total, such that the rows are pairwise orthogonal of squared length at
least `L`. The multiplicities may be negative. -/
def Conf (m : ℕ) (T : ℤ) (L : ℝ) (N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → Fin m → ℝ) (p : Fin m → ℤ),
    Fintype.card ι = N ∧ (∀ l, ∑ i, |x l i| ≤ 1) ∧
    (∀ i j, i ≠ j → ∑ l, x l i * x l j = 0) ∧
    (∀ i, L ≤ p i + ∑ l, x l i ^ 2) ∧ (N : ℤ) + ∑ i, p i = T

/-- If there are many columns, their number can be reduced. -/
theorem Conf.step {m : ℕ} (hm : 1 ≤ m) {T : ℤ} {L : ℝ} {N : ℕ} (hT : (T : ℝ) < m * L + m)
    (h : Conf m T L N) (hN : 4 * m * (4 * m ^ 2 + 2 * m) ≤ N) : ∃ N' < N, Conf m T L N' := by
  classical
  obtain ⟨ι, _, x, p, hcard, hx, horth, hrow, hT'⟩ := h
  -- a largest entry of every column
  have hmax : ∀ l, ∃ i, ∀ j, |x l j| ≤ |x l i| := by
    intro l
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) (fun i => |x l i|)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩
  choose c hc using hmax
  have hc1 : ∀ l, |x l (c l)| ≤ 1 := fun l =>
    (Finset.single_le_sum (f := fun i => |x l i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (c l))).trans (hx l)
  have hη : ∀ l, 1 - |x l (c l)| ≤ 1 - ∑ i, x l i ^ 2 := by
    intro l
    have h1 : ∑ i, x l i ^ 2 ≤ |x l (c l)| * ∑ i, |x l i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right (hc l i) (abs_nonneg _)
    have h2 : |x l (c l)| * ∑ i, |x l i| ≤ |x l (c l)| * 1 :=
      mul_le_mul_of_nonneg_left (hx l) (abs_nonneg _)
    linarith
  have htot : ∑ l, (1 - |x l (c l)|) < m := by
    have h1 : ∑ l, (1 - |x l (c l)|) ≤ ∑ l, (1 - ∑ i, x l i ^ 2) :=
      Finset.sum_le_sum fun l _ => hη l
    have h2 : ∑ l, (1 - ∑ i, x l i ^ 2) = N - ∑ i, ∑ l, x l i ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
        Finset.sum_comm]
    have h3 : ∑ _i : Fin m, L ≤ ∑ i, ((p i : ℝ) + ∑ l, x l i ^ 2) :=
      Finset.sum_le_sum fun i _ => hrow i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib] at h3
    have h4 : (N : ℝ) + ∑ i, (p i : ℝ) = T := by exact_mod_cast hT'
    linarith
  -- a one-coloured block of small weight
  set k := 4 * m ^ 2 + 2 * m with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨B, t, hBk, hBt, hBη⟩ : ∃ (B : Finset ι) (t : Fin m), B.card = k ∧
      (∀ l ∈ B, c l = t) ∧ ∑ l ∈ B, (1 - |x l (c l)|) < 2 / 5 := by
    by_contra hcon
    push Not at hcon
    have h1 := block_sum (fun l => 1 - |x l (c l)|) c hk0 (δ := 2 / 5) (by norm_num)
      (fun l => sub_nonneg.mpr (hc1 l)) (fun B hB ⟨t, ht⟩ => hcon B t hB ht)
      (Fintype.card ι) Finset.univ (by rw [Finset.card_univ])
    rw [Finset.card_univ, hcard, Fintype.card_fin] at h1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 := mul_lt_mul_of_pos_left htot hk'
    have h3 : (4 * m * k : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [mul_pos hm' hk']
  -- change the signs of the columns in the block
  let σ : ι → ℝ := fun l => if 0 ≤ x l t then 1 else -1
  have hσ : ∀ l, σ l * σ l = 1 := by
    intro l; simp only [σ]; split_ifs <;> norm_num
  have hσa : ∀ l, |σ l| = 1 := by
    intro l; simp only [σ]; split_ifs <;> simp
  have hσt : ∀ l, σ l * x l t = |x l t| := by
    intro l
    simp only [σ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  obtain ⟨J, _, z, p', hJ, hz, hz1, hz2, hz3⟩ := block_replace t
    (fun (l : {l // l ∈ B}) i => σ l * x l i)
    (fun l => by simpa only [abs_mul, hσa, one_mul] using hx l)
    (fun l => by rw [hσt]; exact abs_nonneg _)
    (by
      have h1 : ∑ l : {l // l ∈ B}, (1 - σ l * x l t) = ∑ l ∈ B, (1 - |x l (c l)|) := by
        rw [← Finset.sum_coe_sort B]
        exact Finset.sum_congr rfl fun l _ => by rw [hσt, hBt l.1 l.2]
      rw [h1]; exact hBη.le)
  have hprod : ∀ (l : ι) (i j : Fin m), σ l * x l i * (σ l * x l j) = x l i * x l j := by
    intro l i j
    linear_combination (x l i * x l j) * hσ l
  have hsum : ∀ g : ι → ℝ, ∑ l : {l // l ∈ B}, g l + ∑ l : {l // l ∉ B}, g l = ∑ l, g l :=
    fun g => by convert Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ B) g
  have hB1 : Fintype.card {l // l ∈ B} = k := by rw [Fintype.card_coe, hBk]
  have hkN : k ≤ N := by rw [← hBk, ← hcard]; exact Finset.card_le_univ B
  have hB2 : Fintype.card {l // l ∉ B} = N - k := by
    rw [Fintype.card_subtype_compl, hcard, hB1]
  refine ⟨N - k + Fintype.card J, by omega, {l // l ∉ B} ⊕ J, inferInstance,
    Sum.elim (fun l => x l.1) z, fun i => p i + p' i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, hB2]
  · rintro (l | l)
    · exact hx l.1
    · exact hz l
  · intro i j hij
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hz1 i j hij]
    simp only [hprod]
    rw [add_comm, hsum fun l => x l i * x l j, horth i j hij]
  · intro i
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 := hz2 i
    have h2 : ∑ l : {l // l ∈ B}, (σ l * x l i) ^ 2 = ∑ l : {l // l ∈ B}, x l i ^ 2 :=
      Finset.sum_congr rfl fun l _ => by rw [sq, hprod, sq]
    rw [h2] at h1
    have h3 := hsum fun l => x l i ^ 2
    push_cast
    linarith [hrow i]
  · rw [Finset.sum_add_distrib]
    rw [hB1] at hz3
    push_cast [Nat.cast_sub hkN]
    linarith

/-- A configuration can be chosen with fewer than `4m(4m² + 2m)` columns. -/
theorem Conf.exists_small {m : ℕ} (hm : 1 ≤ m) {T : ℤ} {L : ℝ} (hT : (T : ℝ) < m * L + m) :
    ∀ {N : ℕ}, Conf m T L N → ∃ N' < 4 * m * (4 * m ^ 2 + 2 * m), Conf m T L N' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro h
    rcases Nat.lt_or_ge N (4 * m * (4 * m ^ 2 + 2 * m)) with h1 | h1
    · exact ⟨N, h1, h⟩
    · obtain ⟨N', hN', h2⟩ := h.step hm hT h1
      exact ih N' hN' h2

/-- If all rows are much longer than the number of columns, every unit vector occurs, and an
identity block can be removed. -/
theorem Conf.remove_units {m n N : ℕ} {L : ℝ} (h : Conf m ((n : ℤ) + m) L N) (hL : (N : ℝ) + 1 ≤ L)
    (hL1 : 1 < L) : ∃ (κ : Type) (_ : Fintype κ), Fintype.card κ = n ∧ Fit (Fin m) κ (L - 1) := by
  classical
  obtain ⟨ι, _, x, p, hcard, hx, horth, hrow, hT⟩ := h
  have hp : ∀ i, 1 ≤ p i := by
    intro i
    have h1 : ∑ l, x l i ^ 2 ≤ ∑ _l : ι, (1 : ℝ) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← sq_abs]
      refine pow_le_one₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun i => |x l i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hx l))
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one] at h1
    have h2 : (1 : ℝ) ≤ p i := by linarith [hrow i]
    exact_mod_cast h2
  have hpn : ∀ i, (((p i - 1).toNat : ℕ) : ℝ) = p i - 1 := by
    intro i
    have : (((p i - 1).toNat : ℕ) : ℤ) = p i - 1 := Int.toNat_of_nonneg (by linarith [hp i])
    exact_mod_cast this
  let Λ : Fin m → ℝ := fun i => ∑ l, x l i ^ 2 + (p i - 1)
  have hΛ : ∀ i, L - 1 ≤ Λ i := fun i => by simp only [Λ]; linarith [hrow i]
  have hΛ0 : ∀ i, 0 < Λ i := fun i => lt_of_lt_of_le (by linarith) (hΛ i)
  let r : Fin m → ℝ := fun i => Real.sqrt ((L - 1) / Λ i)
  have hr0 : ∀ i, 0 ≤ r i := fun i => Real.sqrt_nonneg _
  have hr1 : ∀ i, r i ≤ 1 := fun i =>
    Real.sqrt_le_one.mpr ((div_le_one (hΛ0 i)).mpr (hΛ i))
  have hr2 : ∀ i, r i * r i * Λ i = L - 1 := by
    intro i
    simp only [r]
    rw [Real.mul_self_sqrt (div_nonneg (by linarith) (hΛ0 i).le)]
    exact div_mul_cancel₀ _ (hΛ0 i).ne'
  refine ⟨ι ⊕ (Σ i : Fin m, Fin (p i - 1).toNat), inferInstance, ?_,
    fun i => Sum.elim (fun l => r i * x l i) (fun u => r i * if u.1 = i then 1 else 0), ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sigma, hcard]
    simp only [Fintype.card_fin]
    have h1 : (((∑ i, (p i - 1).toNat : ℕ)) : ℤ) = ∑ i, (p i - 1) := by
      push_cast
      exact Finset.sum_congr rfl fun i _ => by
        have := hp i
        omega
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    have h2 : ((N + ∑ i, (p i - 1).toNat : ℕ) : ℤ) = n := by
      rw [Nat.cast_add, h1]; linarith
    exact_mod_cast h2
  · intro i j
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_sigma]
    have h1 : ∑ l, r i * x l i * (r j * x l j) = r i * r j * ∑ l, x l i * x l j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ite_true]
        rw [hpn i, ← hr2 i]
        simp only [Λ, ← sq]
        ring
      · intro a _ ha
        simp [ha]
      · simp
    · rw [ite_eq_right hij, horth i j hij, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a = i
      · have : a ≠ j := fun h => hij (ha.symm.trans h)
        simp [this]
      · simp [ha]
  · rintro (l | u)
    · simp only [Sum.elim_inl]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hx l)
      rw [abs_mul, abs_of_nonneg (hr0 i)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hr1 i)
    · simp only [Sum.elim_inr]
      rw [Finset.sum_eq_single u.1]
      · rw [ite_eq_left rfl, mul_one, abs_of_nonneg (hr0 _)]; exact hr1 _
      · intro a _ ha
        rw [ite_eq_right ha.symm]; simp
      · simp

end Shift

/-! ### The theorem -/

/-- Rows of an optimal matrix: an `m`-cube of edge `S` in the unit `(n+m)`-cube with `n ≥ 25 m⁴` and
`S² > n/m` gives an `m`-cube of edge `√(S² - 1)` in the unit `n`-cube. -/
theorem CubeFits.shift {m n : ℕ} (hm : 1 ≤ m) (hn : 25 * m ^ 4 ≤ n) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : (n : ℝ) < m * S ^ 2) (h : CubeFits m (n + m) S) : CubeFits m n (Real.sqrt (S ^ 2 - 1)) := by
  obtain ⟨U, hU, hrow⟩ := (cubeFits_iff hS0).mp h
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hUU : ∀ i j, ∑ l, U l i * U l j = if i = j then 1 else 0 := by
    intro i j
    have h1 : (Matrix.transpose U * U) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by rw [hU]
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa only [Matrix.transpose_apply] using h1
  have hconf : Shift.Conf m ((n : ℤ) + m) (S ^ 2) (n + m) := by
    refine ⟨Fin (n + m), inferInstance, fun l i => S * U l i, fun _ => 0, by simp, ?_, ?_, ?_, ?_⟩
    · intro l
      calc ∑ i, |S * U l i| = S * ∑ i, |U l i| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_of_nonneg hS0]
        _ ≤ 1 := hrow l
    · intro i j hij
      have h1 : ∑ l, S * U l i * (S * U l j) = S ^ 2 * ∑ l, U l i * U l j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hUU i j, ite_eq_right hij, mul_zero]
    · intro i
      have h1 : ∑ l, (S * U l i) ^ 2 = S ^ 2 * ∑ l, U l i * U l i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hUU i i, ite_eq_left rfl]; simp
    · simp
  obtain ⟨N, hN, hconf'⟩ := hconf.exists_small hm (by push_cast; linarith)
  have h1 : (25 : ℝ) * m ^ 4 ≤ n := by exact_mod_cast hn
  have h2 : (25 : ℝ) * m ^ 3 < S ^ 2 := by
    have : (m : ℝ) * (25 * m ^ 3) < m * S ^ 2 := by nlinarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have h3 : N + 1 ≤ 25 * m ^ 3 := by
    have h4 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by norm_num)
    have h5 : 4 * m * (4 * m ^ 2 + 2 * m) = 16 * m ^ 3 + 8 * m ^ 2 := by ring
    have h6 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm
    omega
  have h3' : (N : ℝ) + 1 ≤ 25 * m ^ 3 := by exact_mod_cast h3
  have h7 : (1 : ℝ) ≤ m ^ 3 := one_le_pow₀ hm'
  obtain ⟨κ, _, hκ, hfit⟩ := hconf'.remove_units (by linarith) (by linarith)
  have h8 : 0 < S ^ 2 - 1 := by linarith
  refine Fit.cubeFits (Real.sqrt_pos.mpr h8) (Fintype.card_fin m) hκ ?_
  rwa [Real.sq_sqrt h8.le]

/-- Copies of the identity matrix and zero columns. -/
theorem fit_floor (m n : ℕ) : Fit (Fin m) ((Fin (n / m) × Fin m) ⊕ Fin (n % m)) ((n / m : ℕ) : ℝ) := by
  refine ⟨fun i => Sum.elim (fun u => if u.2 = i then 1 else 0) (fun _ => 0), ?_, ?_⟩
  · intro i j
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = i
      · have : b ≠ j := fun h => hij (hb.symm.trans h)
        simp [this]
      · simp [hb]
  · rintro (u | u)
    · simp only [Sum.elim_inl]
      rw [Finset.sum_eq_single u.2]
      · simp
      · intro a _ ha
        rw [ite_eq_right ha.symm]; simp
      · simp
    · simp

lemma bddAbove_edges {m n : ℕ} (hm : 1 ≤ m) : BddAbove {S : ℝ | 0 ≤ S ∧ CubeFits m n S} := by
  refine ⟨n + 1, ?_⟩
  rintro S ⟨hS0, hS⟩
  have h1 := hS.sq_mul_le hS0
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : S ^ 2 ≤ n := by nlinarith [sq_nonneg S]
  nlinarith [sq_nonneg (S - 1)]

lemma cubeFits_zero {m n : ℕ} (hmn : m ≤ n) : CubeFits m n 0 := by
  rw [cubeFits_iff le_rfl]
  refine ⟨Matrix.of fun l i => if l.1 = i.1 then 1 else 0, ?_, fun j => by simp⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (⟨i.1, lt_of_lt_of_le i.2 hmn⟩ : Fin n)]
  · simp [Fin.ext_iff]
  · intro l _ hl
    have : l.1 ≠ i.1 := fun h => hl (Fin.ext h)
    simp [this]
  · simp

lemma f_nonneg {m n : ℕ} : 0 ≤ f m n := Real.sSup_nonneg fun _ h => h.1

lemma le_f {m n : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS0 : 0 ≤ S) (h : CubeFits m n S) : S ≤ f m n :=
  le_csSup (bddAbove_edges hm) ⟨hS0, h⟩

/-- Shultz's inequality: an identity block can be added. -/
theorem f_add_ge {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : f m n ^ 2 + 1 ≤ f m (n + m) ^ 2 := by
  have key : ∀ S : ℝ, 0 ≤ S → CubeFits m n S → S ^ 2 + 1 ≤ f m (n + m) ^ 2 := by
    intro S hS0 hS
    obtain ⟨U, hU, hrow⟩ := (cubeFits_iff hS0).mp hS
    have hfit : Fit (Fin m) (Fin n) (S ^ 2) := by
      refine ⟨fun i l => S * U l i, ?_, ?_⟩
      · intro i j
        have h1 : (Matrix.transpose U * U) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by rw [hU]
        rw [Matrix.mul_apply, Matrix.one_apply] at h1
        simp only [Matrix.transpose_apply] at h1
        have h2 : ∑ l, S * U l i * (S * U l j) = S ^ 2 * ∑ l, U l i * U l j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h2, h1]; split_ifs <;> simp
      · intro l
        calc ∑ i, |S * U l i| = S * ∑ i, |U l i| := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_of_nonneg hS0]
          _ ≤ 1 := hrow l
    have h1 := hfit.addUnits 1
    have h0 : (0 : ℝ) < S ^ 2 + 1 := by positivity
    have h2 : CubeFits m (n + m) (Real.sqrt (S ^ 2 + 1)) := by
      refine Fit.cubeFits (Real.sqrt_pos.mpr h0) (Fintype.card_fin m) ?_
        (by rw [Real.sq_sqrt h0.le]; simpa using h1)
      simp
    have h3 := le_f hm (Real.sqrt_nonneg _) h2
    calc S ^ 2 + 1 = Real.sqrt (S ^ 2 + 1) ^ 2 := (Real.sq_sqrt h0.le).symm
      _ ≤ f m (n + m) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
  have h1 : 1 ≤ f m (n + m) ^ 2 := by simpa using key 0 le_rfl (cubeFits_zero hmn)
  have h2 : f m n ≤ Real.sqrt (f m (n + m) ^ 2 - 1) := by
    refine csSup_le ⟨0, le_rfl, cubeFits_zero hmn⟩ ?_
    rintro S ⟨hS0, hS⟩
    exact Real.le_sqrt_of_sq_le (by linarith [key S hS0 hS])
  have h3 := pow_le_pow_left₀ f_nonneg h2 2
  rw [Real.sq_sqrt (by linarith)] at h3
  linarith

/-- **Eventual equality in Shultz's inequality.** For all `m ≥ 1` and `n ≥ 25 m⁴`,
`f(m,n+m)² = f(m,n)² + 1`. -/
theorem f_add {m n : ℕ} (hm : 1 ≤ m) (hn : 25 * m ^ 4 ≤ n) : f m (n + m) ^ 2 = f m n ^ 2 + 1 := by
  have hmn : m ≤ n := by
    have h1 : m ^ 1 ≤ m ^ 4 := Nat.pow_le_pow_right hm (by norm_num)
    rw [pow_one] at h1
    omega
  refine le_antisymm ?_ (f_add_ge hm hmn)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- the lower bound `⌊n/m⌋ ≤ f(m,n)²`
  have hfloor : (n : ℝ) / m ≤ f m n ^ 2 + 1 := by
    have hq : 0 < n / m := Nat.div_pos hmn hm
    have hq' : (0 : ℝ) < ((n / m : ℕ) : ℝ) := by exact_mod_cast hq
    have h1 : CubeFits m n (Real.sqrt ((n / m : ℕ) : ℝ)) := by
      refine Fit.cubeFits (Real.sqrt_pos.mpr hq') (Fintype.card_fin m) ?_
        (by rw [Real.sq_sqrt hq'.le]; exact fit_floor m n)
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      rw [mul_comm]; exact Nat.div_add_mod n m
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_f hm (Real.sqrt_nonneg _) h1) 2
    rw [Real.sq_sqrt hq'.le] at h2
    have h3 : (n : ℝ) / m < ((n / m : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hm']
      have h4 : n < (n / m + 1) * m := by
        have := Nat.div_add_mod n m
        have := Nat.mod_lt n hm
        nlinarith
      exact_mod_cast h4
    linarith
  have key : ∀ S : ℝ, 0 ≤ S → CubeFits m (n + m) S → S ^ 2 ≤ f m n ^ 2 + 1 := by
    intro S hS0 hS
    rcases le_or_gt (m * S ^ 2) n with h1 | h1
    · refine le_trans ?_ hfloor
      rw [le_div_iff₀ hm']; linarith
    · have h2 := le_f hm (Real.sqrt_nonneg _) (hS.shift hm hn hS0 h1)
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      have h4 : (1 : ℝ) ≤ S ^ 2 := by
        have h5 : (m : ℝ) ≤ n := by exact_mod_cast hmn
        by_contra hcon
        nlinarith [not_le.mp hcon]
      rw [Real.sq_sqrt (by linarith)] at h3
      linarith
  have h1 : f m (n + m) ≤ Real.sqrt (f m n ^ 2 + 1) := by
    refine csSup_le ⟨0, le_rfl, cubeFits_zero (by omega)⟩ ?_
    rintro S ⟨hS0, hS⟩
    exact Real.le_sqrt_of_sq_le (key S hS0 hS)
  have h2 := pow_le_pow_left₀ f_nonneg h1 2
  rwa [Real.sq_sqrt (by positivity)] at h2

end CubeInCube
