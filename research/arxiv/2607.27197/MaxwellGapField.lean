import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-! # Strict monotonicity of the axial Coulomb field on a charge-free gap -/

open scoped BigOperators
namespace Arxiv.«2607.27197».CollinearMaxwell

/-- The electric field along a unit-speed line through all the charges. -/
noncomputable def lineField {n : ℕ} (q s : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, q i * (t - s i) / |t - s i| ^ 3

lemma field_term_right {q s x : ℝ} (h : s < x) :
    q * (x - s) / |x - s| ^ 3 = q / (x - s) ^ 2 := by
  rw [abs_of_pos (sub_pos.mpr h)]
  field_simp

lemma field_term_left {q s x : ℝ} (h : x < s) :
    q * (x - s) / |x - s| ^ 3 = -(q / (s - x) ^ 2) := by
  rw [abs_of_neg (sub_neg.mpr h), neg_sub]
  field_simp [sub_ne_zero.mpr h.ne']
  ring

lemma field_term_lt {q s x y : ℝ} (hq : 0 < q) (hxy : x < y)
    (hs : s < x ∨ y < s) :
    q * (y - s) / |y - s| ^ 3 < q * (x - s) / |x - s| ^ 3 := by
  rcases hs with hs | hs
  · rw [field_term_right (hs.trans hxy), field_term_right hs]
    exact div_lt_div_of_pos_left hq (by positivity)
      (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide))
  · rw [field_term_left hs, field_term_left (hxy.trans hs), neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hq (by positivity)
      (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide))

/-- Strict decrease between any two points in the same charge-free interval. -/
theorem lineField_lt {n : ℕ} (hn : 0 < n) {q s : Fin n → ℝ} (hq : ∀ i, 0 < q i)
    {x y : ℝ} (hxy : x < y) (hgap : ∀ i, s i < x ∨ y < s i) :
    lineField q s y < lineField q s x := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => field_term_lt (hq i) hxy (hgap i))

/-- Two distinct axial zeros must be separated by a charge location. -/
theorem charge_between_zeros {n : ℕ} (hn : 0 < n) {q s : Fin n → ℝ}
    (hq : ∀ i, 0 < q i) {x y : ℝ} (hxy : x < y)
    (hx : lineField q s x = 0) (hy : lineField q s y = 0) :
    ∃ i, x ≤ s i ∧ s i ≤ y := by
  by_contra! h
  have hlt := lineField_lt hn hq hxy (fun i => by
    by_cases hi : x ≤ s i
    · exact Or.inr (h i hi)
    · exact Or.inl (lt_of_not_ge hi))
  linarith

#print axioms Arxiv.«2607.27197».CollinearMaxwell.field_term_right
#print axioms Arxiv.«2607.27197».CollinearMaxwell.field_term_left
#print axioms Arxiv.«2607.27197».CollinearMaxwell.field_term_lt
#print axioms Arxiv.«2607.27197».CollinearMaxwell.lineField_lt
#print axioms Arxiv.«2607.27197».CollinearMaxwell.charge_between_zeros
end Arxiv.«2607.27197».CollinearMaxwell
