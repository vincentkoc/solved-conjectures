import SingmasterDeepValueCount

/-! Counting the tetrahedral gaps where the actual multiplicity departs from the triangular pattern. -/
namespace Singmaster.MultiplicityGaps

open Finset

def gapDefect (n : ℕ) : Prop := ∃ t : ℕ,
  n.choose 3 < t ∧ t < (n+1).choose 3 ∧ (Singmaster.solutions t).ncard ≠ baseline t

private theorem deep_in_gap {n t : ℕ} (hn : 6 ≤ n) (lo : n.choose 3 < t)
    (hi : t < (n+1).choose 3) (bad : (Singmaster.solutions t).ncard ≠ baseline t) :
    beyond 4 t := by
  have bound := Nat.choose_le_choose 3 hn
  rw [show Nat.choose 6 3 = 20 by decide] at bound
  obtain ⟨a,k,hk,ha,eq⟩ := (original_defect_iff (by omega)).1 bad
  refine ⟨a,k,?_,ha,eq⟩
  by_contra! small
  have : k=3 := by omega
  subst k
  by_cases order : a≤n
  · have := Nat.choose_le_choose 3 order
    omega
  · have := Nat.choose_le_choose 3 (show n+1≤a by omega)
    omega

open scoped Classical in
theorem bad_gap_count {A B L : ℕ} (hA : 6≤A) (cut : B.choose 3≤L^8) :
    ((Ico A B).filter gapDefect).card ≤ 4*(4+3*L^2)+(8+4*L)^2 := by
  classical
  let domain := (Ico A B).filter gapDefect
  let witness (n : ℕ) := if h : gapDefect n then h.choose else 0
  have property {n : ℕ} (h : n ∈ domain) : n.choose 3 < witness n ∧
      witness n < (n+1).choose 3 ∧ (Singmaster.solutions (witness n)).ncard ≠ baseline (witness n) := by
    have g : gapDefect n := (mem_filter.mp h).2
    simpa [witness, g] using g.choose_spec
  apply le_trans _ (deep_value_count cut)
  apply card_le_card_of_injOn witness
  · intro n h
    obtain ⟨lo,hi,bad⟩ := property h
    obtain ⟨left,right⟩ := mem_Ico.mp (mem_filter.mp h).1
    have bound := Nat.choose_le_choose 3 (show n+1≤B by omega)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), deep_in_gap (by omega) lo hi bad⟩
  · intro n hn m hm eq
    obtain ⟨ln,un,_⟩ := property hn
    obtain ⟨lm,um,_⟩ := property hm
    rcases lt_trichotomy n m with h|h|h
    · have := Nat.choose_le_choose 3 (show n + 1 ≤ m by omega)
      omega
    · exact h
    · have := Nat.choose_le_choose 3 (show m + 1 ≤ n by omega)
      omega

#print axioms Singmaster.MultiplicityGaps.bad_gap_count

end Singmaster.MultiplicityGaps
