import Green53GrowingShiftTheorem
import Green53RepeatedBallObstruction
import Green53CentralDifferenceErasures

/-! # Both radius conclusions for every choice of distinct bases from a larger list -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53GrowingBasisCovers
namespace Green53GrowingShiftPairs
open scoped Classical

def joint_good {n K : ℕ} (b : Fin K → Frame n) := uniform_hole (growing_scale K) b ∧ rich_differences b

theorem joint_rate (n K : ℕ) (large : shift_threshold K≤n) :
    (univ.filter fun b : Fin K → Frame n => ¬joint_good b).card * 2^(n/32-1) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  have coarse : dimension_threshold K ≤ shift_threshold K := by
    have q : growing_scale K ≤ growing_scale (1024*(K+1)) := by dsimp [growing_scale]; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (Nat.pow_le_pow_left q 2)
  have first := growing_holes n K (coarse.trans large)
  have second := growing_pairs n K large
  have hn : 256≤n := by obtain ⟨_,_,_,_,_,h,_⟩ := shift_parameters K n large; exact h
  let A := univ.filter fun b : Fin K → Frame n => ¬uniform_hole (growing_scale K) b
  let B := univ.filter fun b : Fin K → Frame n => ¬rich_differences b
  let C := univ.filter fun b : Fin K → Frame n => ¬joint_good b
  let all := Fintype.card (Fin K → Frame n)
  have inc : C⊆A∪B := by
    intro b hb
    by_cases h : uniform_hole (growing_scale K) b
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun f => (mem_filter.mp hb).2 ⟨h,f⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have one : A.card*2^(n/32)≤all := (Nat.mul_le_mul_left A.card (Nat.pow_le_pow_right (by decide) (by omega : n/32≤n/2))).trans first
  have add := Nat.add_le_add one second
  have z := Nat.mul_le_mul_right (2^(n/32)) ((card_le_card inc).trans (card_union_le _ _))
  change C.card*2^(n/32-1)≤all
  have sum : C.card*2^(n/32)≤all+all := (by simpa only [Nat.add_mul] using z : C.card*2^(n/32)≤A.card*2^(n/32)+B.card*2^(n/32)).trans add
  rw [show n/32=n/32-1+1 by omega,pow_succ,←Nat.mul_assoc] at sum
  omega

theorem adaptive_pairs (n K : ℕ) (large : shift_threshold K≤n) :
    let L := 2^(n/128/K)
    (univ.filter fun b : Fin L → Frame n => ¬all_selections K joint_good b).card *
      2^(n/128) ≤ Fintype.card (Fin L → Frame n) := by
  have hn : 256≤n := by obtain ⟨_,_,_,_,_,h,_⟩ := shift_parameters K n large; exact h
  apply dictionary_trials _ (2^(n/32-1)) _ (joint_rate n K large) _ (by positivity)
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.div_mul_le_self (n/128) K; omega)

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.joint_good
#print axioms Green53GrowingShiftPairs.joint_rate
#print axioms Green53GrowingShiftPairs.adaptive_pairs
