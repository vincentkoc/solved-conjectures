import Erdos722ConditionalCoreCapacity

/-! The probability of a second Steiner block hit, allowing the two source blocks to intersect. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def blockHit (T : Finset (Finset X)) (A : Finset X) :=
  (univ : Finset (Perm X)).filter fun g => A.map g.toEmbedding∈T

theorem blockHit_count {k : ℕ} (T : Finset (Finset X)) (uniform : ∀ C∈T,C.card=k)
    {A : Finset X} (size : A.card=k) :
    (Fintype.card X).choose k*(blockHit T A).card=Fintype.card (Perm X)*T.card := by
  classical
  have stable (u g : Perm X) (_ : ∀ x∉(univ : Finset X),u x=x) :
      g*u∈(univ : Finset (Perm X)) ↔ g∈univ := by simp
  have eq := protected_count (subset_univ A) (univ : Finset (Perm X)) stable T
  have row (g : Perm X) :
      (((univ : Finset X).powersetCard k).filter fun B => B.map g.toEmbedding∈T).card=T.card := by
    let L := ((univ : Finset X).powersetCard k).filter fun B => B.map g.toEmbedding∈T
    have onto : L.image (fun B => B.map g.toEmbedding)=T := by
      ext C
      constructor
      · intro hc
        obtain ⟨B,hB,rfl⟩ := mem_image.mp hc
        exact (mem_filter.mp hB).2
      · intro hc
        have back : (C.map g.symm.toEmbedding).map g.toEmbedding=C := by
          ext x;simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
        refine mem_image.mpr ⟨C.map g.symm.toEmbedding,mem_filter.mpr ⟨?_,by simpa only [back] using hc⟩,back⟩
        exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,uniform C hc]⟩
    change L.card=T.card
    exact (card_image_of_injective L (map_injective g.toEmbedding)).symm.trans (congrArg Finset.card onto)
  simpa only [blockHit,card_univ,size,row,sum_const,nsmul_eq_mul,Nat.cast_id] using eq

theorem second_block_hit {t k : ℕ} {D T : Finset (Finset X)} (source : D.IsBlockDesign t k)
    (target : uniqueThrough t T) (tk : t≤k) {A B : Finset X}
    (a : A∈D) (b : B∈D) (ne : A≠B) :
    (Fintype.card X-k-t).choose (k-t)*((blockHit T A)∩(blockHit T B)).card≤(blockHit T A).card := by
  let S := B∩A
  let V := B\A
  let U := Aᶜ
  have sa : S⊆A := inter_subset_right
  have apart : Disjoint S U := disjoint_left.mpr fun _ h hh => mem_compl.mp hh (sa h)
  have rest : V⊆U := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have rank : S.card<t := lt_of_not_ge (fun e => ne
    (unique_carrier source e a b sa inter_subset_left))
  have sizeA := source.1 A a
  have sizeB := source.1 B b
  have sz : V.card+S.card=k := (card_sdiff_add_card_inter B A).trans sizeB
  let i := t-S.card
  have si : S.card+i=t := by dsimp [i];omega
  have iv : i≤V.card := by omega
  have sv : S∪V=B := by ext x;simp [S,V];tauto
  have stable (u g : Perm X) (fixed : ∀ x∉U,u x=x) : g*u∈blockHit T A ↔ g∈blockHit T A := by
    have fixA : A.map u.toEmbedding=A := by
      apply eq_of_subset_of_card_le _ (by simp)
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      simpa only [toEmbedding_apply,fixed x (by simpa [U] using hx)] using hx
    have same : A.map (g*u).toEmbedding=A.map g.toEmbedding := by
      calc _ = (A.map u.toEmbedding).map g.toEmbedding := (map_map ..).symm
           _ = _ := by rw [fixA]
    simp [blockHit,same]
  have bound := core_conditional_bound apart rest target si iv (blockHit T A) stable
  have cut : U.card=Fintype.card X-k := by rw [show U=Aᶜ from rfl,card_compl,sizeA]
  have denom : V.card-i=k-t := by omega
  have subsetCount : ((blockHit T A).filter fun g => B.map g.toEmbedding∈T) = blockHit T A∩blockHit T B := by
    ext g;simp [blockHit]
  rw [sv,cut,denom,subsetCount] at bound
  have cmp : (Fintype.card X-k-t).choose (k-t)≤(Fintype.card X-k-i).choose (k-t) :=
    Nat.choose_le_choose _ (by omega)
  exact (Nat.mul_le_mul_right _ cmp).trans bound

#print axioms blockHit_count
#print axioms second_block_hit
end
end Erdos722.BlockRefinements
