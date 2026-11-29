import Green51FiniteUnionOverlap
import Green51OmittedDirectionPointCounts

/-! # Available vertices after accounting for deleted and repeated neighbours -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

def translate (z : V) (C : Finset V) := C.image (fun x => x+z)

theorem translate_card (z : V) (C : Finset V) : (translate z C).card=C.card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem mem_translate {x z : V} {C : Finset V} : x∈translate z C ↔ x+z∈C := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    simpa only [add_assoc,ZModModule.add_self,add_zero] using hc
  · intro h
    exact mem_image.mpr ⟨x+z,h,by simp [add_assoc,ZModModule.add_self]⟩

theorem joint_translates (C T : Finset V) : (T.biUnion (fun z => translate z C))=T+C := by
  ext x
  constructor
  · intro h
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp h
    exact mem_add.mpr ⟨z,hz,x+z,mem_translate.mp hx,by rw [add_left_comm,ZModModule.add_self,add_zero]⟩
  · intro h
    obtain ⟨z,hz,c,hc,rfl⟩ := mem_add.mp h
    exact mem_biUnion.mpr ⟨z,hz,mem_translate.mpr (by simpa [add_comm z c,add_assoc,ZModModule.add_self] using hc)⟩

theorem avoidance_deficit {A T C : Finset V} {j : ℕ} (good : C∈avoiding A T j) :
    (safe_points A C T).card+j+T.card*j ≤ A.card+(∑ z∈T,(translate z C\A).card)+
      ∑ z∈T,∑ w∈T.erase z,(translate z C∩translate w C).card := by
  have cA := (mem_powersetCard.mp (mem_filter.mp good).1).1
  have size := (mem_powersetCard.mp (mem_filter.mp good).1).2
  have dis : Disjoint C (T+C) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨z,hz,c,hc,rfl⟩ := mem_add.mp h
    exact disjoint_left.mp (mem_filter.mp good).2
      (mem_add.mpr ⟨z+c,hx,c,hc,by rw [add_assoc,ZModModule.add_self,add_zero]⟩) hz
  have in_dis : Disjoint C (A∩(T+C)) := dis.mono_right inter_subset_right
  have eq := card_sdiff_add_card_inter A (C∪(T+C))
  rw [inter_union_distrib_left,inter_eq_right.mpr cA,card_union_of_disjoint in_dis,size] at eq
  have lost : (T+C)\A ⊆ T.biUnion (fun z => translate z C\A) := by
    intro x hx
    obtain ⟨mem,missing⟩ := mem_sdiff.mp hx
    rw [←joint_translates] at mem
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp mem
    exact mem_biUnion.mpr ⟨z,hz,mem_sdiff.mpr ⟨h,missing⟩⟩
  have miss := (card_le_card lost).trans (card_biUnion_le ..)
  have reach := card_sdiff_add_card_inter (T+C) A
  rw [inter_comm] at reach
  have charge := union_overlap T (fun z => translate z C)
  rw [joint_translates] at charge
  simp only [translate_card,size,sum_const,nsmul_eq_mul] at charge
  change T.card*j ≤ (T+C).card+∑ z∈T,∑ w∈T.erase z,(translate z C∩translate w C).card at charge
  unfold safe_points
  omega

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.translate
#print axioms Green51BalancedOmissions.translate_card
#print axioms Green51BalancedOmissions.mem_translate
#print axioms Green51BalancedOmissions.joint_translates
#print axioms Green51BalancedOmissions.avoidance_deficit
