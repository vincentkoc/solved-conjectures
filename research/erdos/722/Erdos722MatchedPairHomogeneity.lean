import Erdos722FixedMatchingPairTargets
import Erdos722InvolutionFixedCounts

/-! Even for a prescribed element of a nonabelian group, left translation preserves
both kinds of target. Their total incidences with an exposed set are uniform. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv RegularPacking OddRegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem right_image_commutes_left (g s : G) (A : Finset G) :
    rightImage (A.map (Equiv.mulLeft g).toEmbedding) s =
      (rightImage A s).map (Equiv.mulLeft g).toEmbedding := by
  simp only [rightImage,map_map]
  congr 1
  exact Function.Embedding.ext (fun x => mul_assoc ..)

theorem fixed_shift_preserved (g s : G) (k : ℕ) (z : Finset G×Finset G) :
    z∈shiftTargets s k ↔ pairRelabel (Equiv.mulLeft g) z∈shiftTargets s k := by
  rw [mem_shift_targets,mem_shift_targets]
  let L := Equiv.mulLeft g
  change _ ↔ (z.1.map L.toEmbedding).card=k ∧ Disjoint (z.1.map L.toEmbedding) (z.2.map L.toEmbedding) ∧
    z.2.map L.toEmbedding=rightImage (z.1.map L.toEmbedding) s
  rw [card_map,disjoint_map,right_image_commutes_left,map_inj]

theorem fixed_shift_contacts (s : G) (U : Finset G) (k : ℕ) :
    Fintype.card G*(markedContacts (shiftTargets s k) pairPoints U).card≤
      U.card*((shiftTargets s k).card*(2*k)) := by
  have hom (x y : G) : markedDegree (shiftTargets s k) pairPoints x=markedDegree (shiftTargets s k) pairPoints y := by
    let g := y*x⁻¹
    have xy : Equiv.mulLeft g x=y := by change (y*x⁻¹)*x=y; simp
    exact degree_transport (pairRelabel (Equiv.mulLeft g)) (Equiv.mulLeft g) xy
      (fixed_shift_preserved g s k) (fun z _ => map_pair_points _ z)
  have size (z : Finset G×Finset G) (hz : z∈shiftTargets s k) : (pairPoints z).card=2*k := by
    obtain ⟨sz,disj,im⟩ := mem_shift_targets.mp hz
    rw [pairPoints,card_union_of_disjoint disj,im,sz,rightImage,card_map,sz,two_mul]
  simpa only [sum_congr rfl size,sum_const,nsmul_eq_mul,Nat.cast_id] using
    homogeneous_marked_contacts (shiftTargets s k) pairPoints U hom

#print axioms right_image_commutes_left
#print axioms fixed_shift_preserved
#print axioms fixed_shift_contacts
end
end Erdos722.PrescribedInvolution
