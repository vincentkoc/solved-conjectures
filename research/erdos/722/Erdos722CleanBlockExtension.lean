import Erdos722BlockAvoidingPoints

/-! Extend a set of points by one disjoint design block without inducing any further block. -/
namespace Erdos722.PrescribedPacking
open Finset
noncomputable section

def saturatedPoints {v : ℕ} (D : Finset (Finset (Fin v))) (t : ℕ) (U : Finset (Fin v)) :=
  U ∪ (D.filter fun B => t≤(B∩U).card).biUnion id

theorem saturated_size {v t k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign t k)
    (U : Finset (Fin v)) : (saturatedPoints D t U).card≤U.card+k*U.card.choose t := by
  classical
  let H := D.filter (fun B => t≤(B∩U).card)
  have cap : (H.biUnion id).card≤H.card*k := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _B∈H,k := sum_le_sum fun B h => (design.1 B (mem_filter.mp h).1).le
      _ = _ := by simp
  exact (card_union_le ..).trans (Nat.add_le_add_left
    (cap.trans ((Nat.mul_le_mul_right _ (many_fixed_points design U)).trans_eq (Nat.mul_comm ..))) _)

private theorem small_inter {v t k : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) {B C : Finset (Fin v)} (b : B∈D) (c : C∈D) (diff : C≠B) :
    (C∩B).card<t := by
  by_contra! enough
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq enough
  exact diff ((design.2 A sz).unique ⟨c,sub.trans inter_subset_left⟩ ⟨b,sub.trans inter_subset_right⟩)

theorem clean_block_extension {v t k : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (U : Finset (Fin v)) (tp : 0<t) (gap : 2*t≤k+1) (tk : t≤k)
    (large : 4*k≤v) (room : blockFactor t k*(U.card+k*U.card.choose t)<v) :
    ∃ B∈D,Disjoint B U ∧ ∀ C∈D,C⊆U∪B → C⊆U ∨ C=B := by
  obtain ⟨B,b,apart⟩ := block_avoiding_points design (saturatedPoints D t U) tp tk large
    ((Nat.mul_le_mul_left _ (saturated_size design U)).trans_lt room)
  refine ⟨B,b,apart.mono_right subset_union_left,?_⟩
  intro C c sub
  by_cases eq : C=B
  · exact Or.inr eq
  left
  have small := small_inter design b c eq
  have split : C⊆(C∩U)∪(C∩B) := by
    intro x h
    rcases mem_union.mp (sub h) with a|a
    · exact mem_union_left _ (mem_inter.mpr ⟨h,a⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,a⟩)
  have size := (card_le_card split).trans (card_union_le ..)
  rw [design.1 C c] at size
  have high : t≤(C∩U).card := by omega
  have keep : C⊆saturatedPoints D t U := fun _ h => mem_union_right _ (mem_biUnion.mpr
    ⟨C,mem_filter.mpr ⟨c,high⟩,h⟩)
  intro x h
  exact (mem_union.mp (sub h)).resolve_right (fun hb => Finset.disjoint_left.mp apart hb (keep h))

#print axioms saturatedPoints
#print axioms saturated_size
#print axioms clean_block_extension
end
end Erdos722.PrescribedPacking
