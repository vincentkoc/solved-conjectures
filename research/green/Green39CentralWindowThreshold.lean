import Green39WindowDisagreement

/-! # Approximating a set with many consecutive small translation losses -/

open Finset Green39ProgressionErosion Green39WindowCoarea Green39WindowDisagreement
open Green39CyclicLevelCounts
open scoped Classical

namespace Green39CentralWindowThreshold

/-- The same threshold controls both the number of cyclic runs and the number of edits.
No primality or nonzero-direction assumption is needed for the finite estimate. -/
theorem approximate {p : ℕ} [NeZero p] (T : Finset (ZMod p)) (d : ZMod p)
    {n E : ℕ} (pos : 0 < n) (small : ∀ i ≤ 4*n, (ends T (i • d)).card ≤ E) :
    ∃ S : Finset (ZMod p), 2*n*(ends S d).card ≤ E ∧ (edits T S).card ≤ 8*E := by
  let g := fun j => (ends (level (window T d (4*n)) j) d).card
  have inc : Ico n (3*n) ⊆ range (4*n) := by
    intro j hj
    exact mem_range.mpr (by have := (mem_Ico.mp hj).2; omega)
  have budget : ∑ j ∈ Ico n (3*n), g j ≤ E := by
    calc
      _ ≤ ∑ j ∈ range (4*n), g j := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
      _ = _ := exact_sum T d (4*n)
      _ ≤ _ := small _ le_rfl
  have card : (Ico n (3*n)).card = 2*n := by rw [Nat.card_Ico]; omega
  have exists_j : ∃ j ∈ Ico n (3*n), 2*n*g j ≤ E := by
    by_contra! fail
    have h := sum_le_sum (fun j hj => Nat.succ_le_of_lt (fail j hj))
    simp only [sum_const, nsmul_eq_mul, card, Nat.succ_eq_add_one, ← mul_sum] at h
    have up := Nat.mul_le_mul_left (2*n) budget
    nlinarith
  obtain ⟨j,hj,ends_bound⟩ := exists_j
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  refine ⟨_,ends_bound,?_⟩
  have err := edit_bound T d lo hi (fun i hi => small i hi.le)
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using err) pos

#print axioms approximate

end Green39CentralWindowThreshold
