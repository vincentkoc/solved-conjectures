import Erdos722RefinementOverlapEnergy

/-! # A Plotkin bound for constant-size subsets with a real overlap cap -/
namespace Erdos722.RefinementPacking
open Finset
variable {I X : Type*} [DecidableEq I] [DecidableEq X]

theorem real_overlap_bound (W : Finset I) (hw : W.Nonempty) (U : Finset X) (F : I → Finset X)
    {N : ℕ} {D : ℝ} (sub : ∀ i∈W,F i⊆U) (size : ∀ i∈W,(F i).card=N)
    (cap : ∀ i∈W,∀ j∈W,i≠j → ((F i∩F j).card:ℝ)≤D) :
    (W.card:ℝ)*((N:ℝ)^2-U.card*D)≤U.card*((N:ℝ)-D) := by
  have total : (∑ i∈W,(F i).card)=W.card*N := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_congr (s₁:=W) rfl size
  have e := overlap_energy W U F sub
  rw [total] at e
  have lower : ((W.card:ℝ)*N)^2 ≤ U.card*∑ i∈W,∑ j∈W,((F i∩F j).card:ℝ) := by exact_mod_cast e
  have per (i : I) (hi : i∈W) : (∑ j∈W,((F i∩F j).card:ℝ))≤N+((W.card:ℝ)-1)*D := by
    rw [←add_sum_erase _ _ hi,inter_self,size i hi]
    apply add_le_add_right
    calc _ ≤ ∑ _j∈W.erase i,D := sum_le_sum fun j hj => cap i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
         _ = _ := by simp [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr hw)]
  have upper := sum_le_sum per
  simp only [sum_const,nsmul_eq_mul] at upper
  have all := lower.trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))
  have pos : 0<(W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  apply le_of_mul_le_mul_left (a:=↑W.card) _ pos
  nlinarith only [all]

#print axioms real_overlap_bound
end Erdos722.RefinementPacking
