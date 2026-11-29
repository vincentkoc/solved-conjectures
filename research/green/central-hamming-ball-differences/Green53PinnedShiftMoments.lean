import Green53RelativeCoordinateRank
import Green53PinnedHammingRows

/-! # Conditional agreement counts with unrestricted coordinates in one fixed block -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

local notation "F" => ZMod 2

theorem local_samples {n : ℕ} {J : Type*} [DecidableEq J] (a : J → Cube n →ₗ[F] F)
    (P N : Finset J) (u c : J → F) {T : Finset J} (sub : T ⊆ N) (dis : Disjoint P N)
    (pin : Function.Surjective (coordinate_map a P)) (extra : Function.Surjective (coordinate_map a (P ∪ T))) :
    ((cylinder a P u).filter fun x => T ⊆ agreeing_bits a N c x).card * 2^T.card =
      (cylinder a P u).card := by
  classical
  have apart := dis.mono_right sub
  have rank := rank_budget a (P ∪ T) extra
  rw [card_union_of_disjoint apart] at rank
  rw [extended_sample a P T N apart sub,cylinder_count _ _ extra,card_union_of_disjoint apart,
    cylinder_count _ _ pin,←pow_add]
  congr 1
  omega

theorem relative_row {n : ℕ} {J : Type*} [DecidableEq J] (a : J → Cube n →ₗ[F] F)
    (C P N : Finset J) (u c : J → F) (D s t : ℕ) (free : relative_independence a C D)
    (dis : Disjoint P N) (size : (P \ C).card+t ≤ D) :
    ((cylinder a P u).filter fun x => s ≤ (agreeing_bits a N c x).card).card * s.choose t * 2^t ≤
      (cylinder a P u).card * N.card.choose t := by
  apply agreement_count _ N _ (fun _ _ => filter_subset _ _) s t
  intro T hT
  obtain ⟨sub,count⟩ := mem_powersetCard.mp hT
  have incl : (P ∪ T) \ C ⊆ (P \ C) ∪ T := by
    intro j hj
    obtain ⟨h,hc⟩ := mem_sdiff.mp hj
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hc⟩)
    · exact mem_union_right _ h
  have bound := (card_le_card incl).trans (card_union_le _ _)
  rw [←count]
  exact (local_samples a P N u c sub dis (relative_onto a C P D free (by omega))
    (relative_onto a C (P ∪ T) D free (by omega))).le

end Green53PairedComplements

#print axioms Green53PairedComplements.local_samples
#print axioms Green53PairedComplements.relative_row
