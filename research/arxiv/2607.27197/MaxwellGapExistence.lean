import MaxwellAxisEquilibria

/-! # Equilibria forced by adjacent charges of the same sign -/

open Finset Set

namespace Arxiv.«2607.27197».CollinearMaxwell

/-- Clear the squared distances using the signs that are fixed on one gap. -/
noncomputable def numerator {n : ℕ} (c s : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, c i * ∏ j ∈ univ.erase i, (x - s j)^2

lemma continuous_numerator {n : ℕ} (c s : Fin n → ℝ) : Continuous (numerator c s) := by
  unfold numerator
  fun_prop

lemma numerator_charge {n : ℕ} (c s : Fin n → ℝ) (k : Fin n) :
    numerator c s (s k) = c k * ∏ j ∈ univ.erase k, (s k - s j)^2 := by
  unfold numerator
  apply sum_eq_single k
  · intro j _ hj
    have hz : ∏ i ∈ univ.erase j, (s k - s i)^2 = 0 := by
      apply prod_eq_zero (i := k) (by simp [Ne.symm hj])
      simp
    rw [hz, mul_zero]
  · simp

lemma positive_others {n : ℕ} {s : Fin n → ℝ} (hs : Function.Injective s) (k : Fin n) :
    0 < ∏ j ∈ univ.erase k, (s k - s j)^2 := by
  apply prod_pos
  intro j hj
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun e => (mem_erase.mp hj).1 (hs e).symm))

lemma numerator_on_gap {n : ℕ} (q s : Fin n → ℝ) {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hgap : ∀ i, s i ≤ a ∨ b ≤ s i) :
    numerator (fun i => if s i ≤ a then q i else -q i) s x =
      lineField q s x * ∏ i, (x - s i)^2 := by
  unfold numerator lineField
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← prod_erase_mul univ (fun j => (x - s j)^2) (mem_univ i)]
  dsimp only
  by_cases hi : s i ≤ a
  · have hi' := hi.trans_lt hx.1
    rw [if_pos hi, field_term_right hi']
    field_simp [sub_ne_zero.mpr hi'.ne']
  · have hi' := hx.2.trans_le ((hgap i).resolve_left hi)
    rw [if_neg hi, field_term_left hi']
    have hsq : (s i - x)^2 = (x - s i)^2 := by ring
    rw [hsq]
    field_simp [sub_ne_zero.mpr hi'.ne]

/-- Two adjacent positive charges force an axial zero even if all other strengths have
arbitrary signs. -/
theorem exists_gap_zero {n : ℕ} (q s : Fin n → ℝ) (hs : Function.Injective s)
    (i j : Fin n) (hij : s i < s j) (hi : 0 < q i) (hj : 0 < q j)
    (hgap : ∀ k, s k ≤ s i ∨ s j ≤ s k) :
    ∃ x ∈ Ioo (s i) (s j), lineField q s x = 0 := by
  let c (k : Fin n) := if s k ≤ s i then q k else -q k
  have hleft : 0 < numerator c s (s i) := by
    rw [numerator_charge]
    exact mul_pos (by simpa [c] using hi) (positive_others hs i)
  have hright : numerator c s (s j) < 0 := by
    rw [numerator_charge]
    exact mul_neg_of_neg_of_pos (by simpa [c, not_le.mpr hij] using hj) (positive_others hs j)
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Ioo' hij.le (continuous_numerator c s).continuousOn
    (show (0 : ℝ) ∈ Ioo (numerator c s (s j)) (numerator c s (s i)) from ⟨hright,hleft⟩)
  refine ⟨x,hx,?_⟩
  rw [show numerator c s x = _ from numerator_on_gap q s hx hgap] at hzero
  apply (mul_eq_zero.mp hzero).resolve_right
  apply ne_of_gt
  apply prod_pos
  intro k _
  apply sq_pos_of_ne_zero
  rcases hgap k with h | h
  · exact sub_ne_zero.mpr (h.trans_lt hx.1).ne'
  · exact sub_ne_zero.mpr (hx.2.trans_le h).ne

#print axioms Arxiv.«2607.27197».CollinearMaxwell.continuous_numerator
#print axioms Arxiv.«2607.27197».CollinearMaxwell.numerator_charge
#print axioms Arxiv.«2607.27197».CollinearMaxwell.positive_others
#print axioms Arxiv.«2607.27197».CollinearMaxwell.numerator_on_gap
#print axioms Arxiv.«2607.27197».CollinearMaxwell.exists_gap_zero
end Arxiv.«2607.27197».CollinearMaxwell
