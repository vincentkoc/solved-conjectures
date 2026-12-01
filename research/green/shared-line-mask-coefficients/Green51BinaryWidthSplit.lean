import Green51SparseMaskSeedTransport

/-! # Two complementary summand sets of prescribed binary sizes -/

open scoped Pointwise

open Finset Green33BinaryDirections Green33MultiplicityGraphLift
open scoped Classical Pointwise

namespace Green51SharedLines

private theorem axis_data {U K : Type*} [AddCommGroup U] [Fintype U]
    [AddCommGroup K] [DecidableEq K] (f : U →+ K) (inj : Function.Injective f) :
    let A := (univ : Finset U).image f
    A.card=Fintype.card U ∧ A-A=A := by
  classical
  let A := (univ : Finset U).image f
  change A.card=Fintype.card U ∧ A-A=A
  constructor
  · exact (card_image_of_injective _ inj).trans card_univ
  · ext x
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp h
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨u-v,mem_univ _,f.map_sub ..⟩
    · intro hx
      have zero : 0 ∈ A := mem_image.mpr ⟨0,mem_univ _,f.map_zero⟩
      simpa only [sub_zero] using sub_mem_sub hx zero

theorem binary_split {K : Type*} [Field K] [CharP K 2] [DecidableEq K] [Fintype K]
    (a b : ℕ) (size : Fintype.card K=2^(a+b)) :
    ∃ A B : Finset K,A+B=univ ∧ A.card=2^a ∧ B.card=2^b ∧ A-A=A ∧ B-B=B := by
  classical
  have two (x : Cube a × Cube b) : x+x=0 := Prod.ext (cube_two _) (cube_two _)
  have sz : Fintype.card (Cube a × Cube b)=Fintype.card K := by
    rw [Fintype.card_prod,cube_card,cube_card,size,pow_add]
  obtain ⟨e⟩ := elementary_equiv two (fun x : K => CharTwo.add_self_eq_zero x) sz
  let f : Cube a →+ K := e.toAddMonoidHom.comp (AddMonoidHom.inl (Cube a) (Cube b))
  let g : Cube b →+ K := e.toAddMonoidHom.comp (AddMonoidHom.inr (Cube a) (Cube b))
  have fi : Function.Injective f := fun u v equal => congrArg Prod.fst (e.injective equal)
  have gi : Function.Injective g := fun u v equal => congrArg Prod.snd (e.injective equal)
  obtain ⟨ac,ad⟩ := axis_data f fi
  obtain ⟨bc,bd⟩ := axis_data g gi
  refine ⟨_,_,?_,ac.trans (cube_card a),bc.trans (cube_card b),ad,bd⟩
  apply eq_univ_of_forall
  intro z
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective z
  refine mem_add.mpr ⟨_,mem_image_of_mem f (mem_univ u),_,mem_image_of_mem g (mem_univ v),?_⟩
  change e (u,0)+e (0,v)=e (u,v)
  rw [←e.map_add]
  simp

end Green51SharedLines

#print axioms Green51SharedLines.binary_split
