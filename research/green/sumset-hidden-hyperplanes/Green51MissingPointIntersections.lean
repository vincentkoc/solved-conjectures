import Green51BinaryHyperplanePairs

/-! # Two distinct binary hyperplanes avoiding one point meet in a quarter of the space -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw
open scoped Classical

theorem binary_value {a b c : Cube 1} (ha : a≠c) (hb : b≠c) : a=b := by
  by_contra ab
  have bound := card_le_univ ({a,b,c} : Finset (Cube 1))
  have ca : Fintype.card (Cube 1)=2 := by simp [Cube,Fintype.card_fun,ZMod.card]
  rw [ca] at bound
  simp [ab,ha,hb] at bound

theorem common_missing_intersection {n : ℕ} {S T : Finset (Cube (n+2))} (hs : S∈flatFamily (n+2) 1)
    (ht : T∈flatFamily (n+2) 1) (distinct : S≠T) {w : Cube (n+2)} (ws : w∉S) (wt : w∉T) :
    (S∩T).card=2^n := by
  obtain ⟨f,hf,y,rfl⟩ := mem_family.mp hs
  obtain ⟨g,hg,z,rfl⟩ := mem_family.mp ht
  let S := fibre f y
  let T := fibre g z
  change (S∩T).card=2^n
  have sz (l : Cube (n+2) →ₗ[ZMod 2] Cube 1) (onto : Function.Surjective l) (a : Cube 1) :
      (fibre l a).card=2*2^n := by rw [onto_size l onto,show n+2-1=n+1 by omega,pow_succ,Nat.mul_comm]
  have sSize : S.card=2*2^n := sz _ hf _
  have tSize : T.card=2*2^n := sz _ hg _
  have cap : (S∩T).card≤2^n := quarter_hyperplanes hs ht distinct
  have pop : Fintype.card (Cube (n+2))=4*2^n := by
    simp [Cube,Fintype.card_fun,ZMod.card,pow_add];ring
  have small : S∪T⊆univ.erase w := by
    intro x hx
    apply mem_erase.mpr
    exact ⟨by rintro rfl;exact (mem_union.mp hx).elim ws wt,mem_univ _⟩
  have uc := card_le_card small
  rw [card_erase_of_mem (mem_univ w),card_univ,pop] at uc
  have pos : 0<(S∩T).card := by have h := card_union_add_card_inter S T; have := Nat.two_pow_pos n;omega
  obtain ⟨q,hq⟩ := card_pos.mp pos
  obtain ⟨p,hp,np⟩ := Finset.not_subset.mp (show ¬S⊆T from fun h => distinct (eq_of_subset_of_card_le h (tSize.trans sSize.symm).le))
  have fp : f p=y := (mem_filter.mp hp).2
  have fq : f q=y := (mem_filter.mp (mem_inter.mp hq).1).2
  have gp : g p≠z := fun h => np (mem_filter.mpr ⟨mem_univ _,h⟩)
  have gq : g q=z := (mem_filter.mp (mem_inter.mp hq).2).2
  have rev : (S \ T).card≤(S∩T).card := by
    apply card_le_card_of_injOn (fun x => x+(q-p)) _ (add_left_injective (q-p)).injOn
    intro x hx
    have fx : f x=y := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have gx : g x=g p := binary_value (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)) gp
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [map_add,map_sub,fx,fq,fp,sub_self,add_zero]⟩,
      mem_filter.mpr ⟨mem_univ _,by rw [map_add,map_sub,gx,gq];abel⟩⟩
  have := card_sdiff_add_card_inter S T
  omega

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.binary_value
#print axioms Green51HiddenFlatSampling.common_missing_intersection
