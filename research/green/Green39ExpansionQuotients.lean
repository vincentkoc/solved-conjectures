import Mathlib

/-! # Cardinalities of full coset fibres and their mixed sumsets -/

open Finset
open scoped Classical Pointwise

namespace Green39ExpansionQuotients

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def lift (H : AddSubgroup G) (W : Finset (G ⧸ H)) : Finset G :=
  univ.filter fun x => QuotientAddGroup.mk' H x ∈ W

omit [DecidableEq G] in
@[simp] theorem mem_lift (H : AddSubgroup G) (W : Finset (G ⧸ H)) (x : G) :
    x ∈ lift H W ↔ QuotientAddGroup.mk' H x ∈ W := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

omit [DecidableEq G] in
theorem lift_card (H : AddSubgroup G) (W : Finset (G ⧸ H)) :
    (lift H W).card = Nat.card H * W.card := by
  classical
  have eq : (↑(lift H W) : Set G) = QuotientAddGroup.mk ⁻¹' (W : Set (G ⧸ H)) := by
    ext x
    exact mem_lift H W x
  have h := Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H (W : Set (G ⧸ H)))
  rw [←eq,Nat.card_prod] at h
  change Nat.card ↥(lift H W)=Nat.card H*Nat.card ↥W at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h

omit [Fintype G] [DecidableEq G] in
theorem comap_card (H : AddSubgroup G) (L : AddSubgroup (G ⧸ H)) :
    Nat.card (L.comap (QuotientAddGroup.mk' H)) = Nat.card H * Nat.card L := by
  rw [←Nat.card_prod]
  exact Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H (L : Set (G ⧸ H)))

theorem lift_buffer (H : AddSubgroup G) (W P : Finset (G ⧸ H)) :
    lift H W+(lift H P-lift H P)+lift H P ⊆ lift H (W+(P-P)+P) := by
  intro x hx
  obtain ⟨u,hu,t,ht,rfl⟩ := mem_add.mp hx
  obtain ⟨w,hw,v,hv,rfl⟩ := mem_add.mp hu
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hv
  apply (mem_lift ..).mpr
  rw [map_add,map_add,map_sub]
  exact mem_add.mpr ⟨_,mem_add.mpr ⟨_,(mem_lift ..).mp hw,_,mem_sub.mpr ⟨_,(mem_lift ..).mp ha,_,(mem_lift ..).mp hb,rfl⟩,rfl⟩,_,(mem_lift ..).mp ht,rfl⟩

#print axioms lift_card
#print axioms comap_card
#print axioms lift_buffer

end Green39ExpansionQuotients
