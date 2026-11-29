import Erdos722PartialPairExposure

/-! The second moment depends on the size of the partial target after inversion. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section

theorem load_square_of_pair_bound {I Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (F : Finset I) (E : I→Finset Ω) (P : ℕ)
    (off : ∀ a∈F,∀ b∈F,a≠b → P*(E a∩E b).card≤(E a).card) :
    P*(∑ w : Ω,(loadAt F E w)^2)≤(P+F.card)*(∑ w : Ω,loadAt F E w) := by
  classical
  rw [load_square,load_total]
  simp only [univ_inter,mul_sum]
  apply sum_le_sum
  intro a ha
  have cap := sum_le_sum (s:=F.erase a) (fun b hb => off a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  have expand := sum_erase_add (s:=F) (f:=fun b => P*(E a∩E b).card) ha
  rw [inter_self] at expand
  rw [←expand,add_mul]
  have room := Nat.mul_le_mul_right (E a).card (card_le_card (erase_subset a F))
  omega

variable {X : Type*} [Fintype X] [DecidableEq X]
theorem target_second_moment {t k : ℕ} {D T : Finset (Finset X)} (d : D.IsBlockDesign t k)
    (target : uniqueThrough t T) (sizes : ∀ B∈T,B.card=k) (tk : t≤k) :
    let P := (Fintype.card X-k-t).choose (k-t)
    P*(∑ g : Perm X,(overlapScore D T g)^2)≤(P+T.card)*(∑ g : Perm X,overlapScore D T g) := by
  let P := (Fintype.card X-k-t).choose (k-t)
  have rev := load_square_of_pair_bound T (blockHit D) P (fun A ha B hb ne =>
    hit_pair_of_small_intersection (design_uniqueThrough d) tk (sizes A ha) (sizes B hb) (rank_of_partial target ha hb ne))
  change P*(∑ g : Perm X,(overlapScore T D g)^2)≤(P+T.card)*(∑ g : Perm X,overlapScore T D g) at rev
  have swap : (∑ g : Perm X,overlapScore D T g)=∑ g : Perm X,overlapScore T D g := overlap_moment_inverse D T id
  rw [overlap_moment_inverse D T (fun z => z^2),swap]
  exact rev

#print axioms load_square_of_pair_bound
#print axioms target_second_moment
end
end Erdos722.BlockRefinements
