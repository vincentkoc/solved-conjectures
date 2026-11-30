import Green87InvariantOrbitBlocks

/-! The full orbit size multiset agrees with the permutation partition.
Fixed points appear as singleton parts. -/

namespace Green87OrbitSizePartition

open Finset Equiv Green87InvariantOrbitBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem moving_orbit {σ : Perm V} {x : V} (hm : x ∈ σ.support) :
    orbit σ x = (σ.cycleOf x).support := by
  ext y
  rw [mem_orbit,Perm.mem_support_cycleOf_iff' (Perm.mem_support.mp hm)]

theorem fixed_orbit {σ : Perm V} {x : V} (hf : x ∉ σ.support) :
    orbit σ x = {x} := by
  ext y
  rw [mem_orbit,mem_singleton]
  exact ⟨fun h => (h.eq_of_left (Perm.notMem_support.mp hf)).symm,fun h => h ▸ Perm.SameCycle.rfl⟩

theorem support_injOn (σ : Perm V) : Set.InjOn (Perm.support : Perm V → Finset V) (σ.cycleFactorsFinset : Set (Perm V)) := by
  intro c hc d hd eq
  obtain ⟨x,hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  exact (Perm.cycle_is_cycleOf hx hc).trans (Perm.cycle_is_cycleOf (eq ▸ hx) hd).symm

theorem decomposition (σ : Perm V) :
    blocks σ = σ.cycleFactorsFinset.image Perm.support ∪
      σ.supportᶜ.image (fun x => {x}) := by
  classical
  ext U
  constructor
  · intro hU
    obtain ⟨x,_,rfl⟩ := mem_image.mp hU
    by_cases hx : x ∈ σ.support
    · exact mem_union_left _ (mem_image.mpr ⟨_,Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx,(moving_orbit hx).symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,mem_compl.mpr hx,(fixed_orbit hx).symm⟩)
  · intro hU
    rcases mem_union.mp hU with hm|hf
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hm
      obtain ⟨x,hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      have hc' := Perm.cycle_is_cycleOf hx hc
      have hm := Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (hc' ▸ hc)
      exact mem_image.mpr ⟨x,mem_univ _,(moving_orbit hm).trans (congrArg Perm.support hc').symm⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
      exact mem_image.mpr ⟨x,mem_univ _,fixed_orbit (mem_compl.mp hx)⟩

theorem disjoint_pieces (σ : Perm V) :
    Disjoint (σ.cycleFactorsFinset.image Perm.support) (σ.supportᶜ.image fun x => {x}) := by
  classical
  apply disjoint_left.mpr
  rintro U hm hf
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hm
  obtain ⟨x,_,eq⟩ := mem_image.mp hf
  have h := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  rw [←eq,card_singleton] at h
  omega

theorem parts (σ : Perm V) :
    (blocks σ).val.map Finset.card=σ.partition.parts := by
  classical
  rw [decomposition,←disjUnion_eq_union _ _ (disjoint_pieces σ)]
  change Multiset.map Finset.card (_+_)=_
  rw [Multiset.map_add,image_val_of_injOn (support_injOn σ),
    image_val_of_injOn (show Set.InjOn (fun x : V => ({x}:Finset V)) _ from
      fun _ _ _ _ h => singleton_injective h),Multiset.map_map,Multiset.map_map,Perm.parts_partition]
  simp [Perm.cycleType,Finset.card_compl]

end Green87OrbitSizePartition

#print axioms Green87OrbitSizePartition.moving_orbit
#print axioms Green87OrbitSizePartition.fixed_orbit
#print axioms Green87OrbitSizePartition.support_injOn
#print axioms Green87OrbitSizePartition.decomposition
#print axioms Green87OrbitSizePartition.disjoint_pieces
#print axioms Green87OrbitSizePartition.parts
