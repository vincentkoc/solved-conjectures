import Erdos722InverseOverlapDistribution

/-! The off-diagonal bound for two prescribed blocks needs only their intersection size. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem hit_pair_of_small_intersection {t k : ℕ} {T : Finset (Finset X)} (target : uniqueThrough t T)
    (tk : t≤k) {A B : Finset X} (sizeA : A.card=k) (sizeB : B.card=k) (rank : (B∩A).card<t) :
    (Fintype.card X-k-t).choose (k-t)*((blockHit T A)∩(blockHit T B)).card≤(blockHit T A).card := by
  let S := B∩A
  change S.card<t at rank
  let V := B\A
  let U := Aᶜ
  have sa : S⊆A := inter_subset_right
  have apart : Disjoint S U := disjoint_left.mpr fun _ h hh => mem_compl.mp hh (sa h)
  have rest : V⊆U := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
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

omit [Fintype X] in
theorem rank_of_partial {t : ℕ} {U : Finset (Finset X)} (unique : uniqueThrough t U)
    {A B : Finset X} (a : A∈U) (b : B∈U) (ne : A≠B) : (B∩A).card<t := by
  by_contra! enough
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq enough
  exact ne (unique size a b (sub.trans inter_subset_right) (sub.trans inter_subset_left))

#print axioms hit_pair_of_small_intersection
#print axioms rank_of_partial
end
end Erdos722.BlockRefinements
