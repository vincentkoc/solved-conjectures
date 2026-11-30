import Green51DistinctQuotientFlats

/-! # Distinct affine carriers of the same size overlap in at most half their points -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green51FixedCodimensionFlats Green51FlatMultiplicityLaw Green53BasisHoles
open scoped Classical

theorem half_intersection {d r : ℕ} {S T : Finset (Cube d)} (hs : S∈flatFamily d r) (ht : T∈flatFamily d r)
    (distinct : S≠T) : 2*(S∩T).card≤ S.card := by
  obtain ⟨f,hf,y,rfl⟩ := mem_family.mp hs
  obtain ⟨g,hg,z,rfl⟩ := mem_family.mp ht
  let S := fibre f y
  let T := fibre g z
  change 2*(S∩T).card≤ S.card
  have size : T.card=S.card := (onto_size g hg z).trans (onto_size f hf y).symm
  have no : ¬S⊆T := fun h => distinct (eq_of_subset_of_card_le h size.le)
  obtain ⟨p,hp,np⟩ := Finset.not_subset.mp no
  rcases (S∩T).eq_empty_or_nonempty with empty|⟨q,hq⟩
  · simp [empty]
  have fp : f p=y := (mem_filter.mp hp).2
  have gp : g p≠z := fun h => np (mem_filter.mpr ⟨mem_univ _,h⟩)
  have fq : f q=y := (mem_filter.mp (mem_inter.mp hq).1).2
  have gq : g q=z := (mem_filter.mp (mem_inter.mp hq).2).2
  have cap : (S∩T).card≤(S \ T).card := by
    apply card_le_card_of_injOn (fun x => x+(p-q)) _ (add_left_injective (p-q)).injOn
    intro x hx
    have fx : f x=y := (mem_filter.mp (mem_inter.mp hx).1).2
    have gx : g x=z := (mem_filter.mp (mem_inter.mp hx).2).2
    apply mem_sdiff.mpr
    constructor
    · exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,map_sub,fx,fp,fq,sub_self,add_zero]⟩
    · intro h
      have w := (mem_filter.mp h).2
      change g (x+(p-q))=z at w
      rw [map_add,map_sub,gx,gq,add_sub_cancel] at w
      exact gp w
  have sum := card_sdiff_add_card_inter S T
  omega

theorem quarter_hyperplanes {n : ℕ} {S T : Finset (Cube (n+2))} (hs : S∈flatFamily (n+2) 1)
    (ht : T∈flatFamily (n+2) 1) (distinct : S≠T) : (S∩T).card≤2^n := by
  have cap := half_intersection hs ht distinct
  obtain ⟨f,onto,y,rfl⟩ := mem_family.mp hs
  rw [onto_size f onto,show n+2-1=n+1 by omega,pow_succ] at cap
  omega

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.half_intersection
#print axioms Green51HiddenFlatSampling.quarter_hyperplanes
