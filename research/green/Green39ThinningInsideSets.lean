import Green39ThinGridCoordinates

/-! # Thinning a prescribed test set on its own uniform slice -/

open Finset Green39ThinGridCoordinates
open scoped Classical

namespace Green39ThinningInsideSets

theorem select {X I : Type*} [DecidableEq X] (S : Finset X) (J : Finset I) (F : I → Finset X)
    {s H M : ℕ} (ne : S.Nonempty) (fit : s ≤ S.card) (ht : H ≤ s)
    (cap : ∀ i∈J,(S∩F i).card ≤ M)
    (cost : (J.card:ℝ)*M.choose H*((s:ℝ)/S.card)^H < 1) :
    ∃ U ⊆ S,U.card=s ∧ ∀ i∈J,(U∩F i).card<H := by
  classical
  let _ : Nonempty S := ne.to_subtype
  let e := Function.Embedding.subtype (·∈S)
  let D := fun i => (univ : Finset S).filter fun x => x.val∈F i
  have full (i : I) : (D i).map e = S∩F i := by
    ext x
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · intro h
      obtain ⟨hs,hf⟩ := mem_inter.mp h
      exact mem_map.mpr ⟨⟨x,hs⟩,mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩
  obtain ⟨V,vs,bound⟩ := thin J D (by simpa using fit) ht
    (fun i hi => by rw [←card_map (f:=e),full];exact cap i hi) (by simpa using cost)
  have sub : V.map e ⊆ S := fun _ hx => V.property_of_mem_map_subtype hx
  refine ⟨V.map e,sub,by simpa using vs,fun i hi => ?_⟩
  have eq : V.map e∩F i = (V∩D i).map e := by
    rw [map_inter,full,←inter_assoc,inter_eq_left.mpr sub]
  rw [eq,card_map]
  exact bound i hi

#print axioms select

end Green39ThinningInsideSets
