import Green51SparseCosetOccupancy

/-! # Three obstructions to covering a target in a sampled double -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical Pointwise
variable {V X Y : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]

noncomputable def crowding (e : V ≃ X × Y) (U : Finset V) (b : ℕ) : Finset (X → Y) :=
  univ.biUnion fun v : V => many_in e (U.image (· - v)) b

theorem edge_mono {S T U : Finset V} (h : S ⊆ T) : sum_edges S U ⊆ sum_edges T U := by
  intro e he
  obtain ⟨sub,sz,sm⟩ := edge_shape he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans h,sz⟩,sm⟩

theorem wedge_mono {E E' : Finset (Finset V)} (h : E ⊆ E') : wedge_set E ⊆ wedge_set E' := by
  intro w hw
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨hm,props⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨h ha,h hb⟩,props⟩,rfl⟩

theorem wedge_support {S U : Finset V} {w : Finset V} (hw : w ∈ wedge_set (sum_edges S U)) :
    w ⊆ S := by
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  exact union_subset (edge_shape ha).1 (edge_shape hb).1

theorem cover_alternative [Module (ZMod 2) V] (e : V ≃ X × Y) (U : Finset V) (f : X → Y) (b t : ℕ)
    (room : 3*b^2+t+1 ≤ U.card) (cover : U ⊆ sample e f + sample e f) :
    f ∈ crowding e U b ∨ f ∈ packing_hits e (wedge_set (sum_edges univ U)) b ∨
      f ∈ packing_hits e (sum_edges univ U) t := by
  classical
  by_cases hc : f ∈ crowding e U b
  · exact Or.inl hc
  right
  let S := sample e f
  let E := sum_edges S U
  have deg (v : V) : (E.filter (v ∈ ·)).card ≤ b := by
    have small : ¬ b ≤ ((U.image (· - v)) ∩ S).card := fun h =>
      hc (mem_biUnion.mpr ⟨v,mem_univ _,many_in_mem h⟩)
    exact (incident_bound S U v).trans (by omega)
  obtain ⟨W,hW,sepW,M,hM,sepM,le⟩ :=
    packing_decomposition E b (fun e he => (edge_shape he).2.1) deg
  have sub : E ⊆ sum_edges univ U := edge_mono (subset_univ _)
  by_cases big : b ≤ W.card
  · exact Or.inl (packing_mem (hW.trans (wedge_mono sub)) sepW big (fun w hw => wedge_support (hW hw)))
  · have lost : W.card*3*b ≤ 3*b^2 := by
      have cmp := Nat.mul_le_mul_right b (Nat.mul_le_mul_right 3 (Nat.le_of_not_ge big))
      nlinarith
    have need := cover_edges cover
    change U.card ≤ E.card+1 at need
    exact Or.inr (packing_mem (hM.trans sub) sepM (by omega) (fun w hw => (edge_shape (hM hw)).1))

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.crowding
#print axioms Green51SparseFlatMatchings.edge_mono
#print axioms Green51SparseFlatMatchings.wedge_mono
#print axioms Green51SparseFlatMatchings.wedge_support
#print axioms Green51SparseFlatMatchings.cover_alternative
