import Erdos722ProtectedSubsetRelabelling

/-! Two ordered pairs of subsets lie in the same permutation orbit exactly when their three cardinalities agree. -/
namespace Erdos722.GlobalOverlap
open Finset Equiv BlockRefinements
variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
private theorem fixed_image (g : Perm X) (U : Finset X) (fix : ∀ x∈U,g x=x) :
    U.map g.toEmbedding=U := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  simpa only [Equiv.toEmbedding_apply,fix y hy] using hy

private theorem preserved_support (g : Perm X) (U : Finset X) (fix : ∀ x∉U,g x=x) :
    U.map g.toEmbedding=U := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  change g y∈U
  by_contra miss
  have eq : g y=y := g.injective (fix _ miss)
  exact miss (eq.symm ▸ hy)

theorem pair_over_fixed {A B D : Finset X} (same : B.card=D.card) (rank : (B∩A).card=(D∩A).card) :
    ∃ g : Perm X,A.map g.toEmbedding=A ∧ B.map g.toEmbedding=D := by
  let V := (B\A)∪(D\A)
  have split : (B\A).card=(D\A).card := by
    have s := card_sdiff_add_card_inter B A
    have t := card_sdiff_add_card_inter D A
    omega
  obtain ⟨u,uf,ui⟩ := exists_perm_within (U:=A) (A:=B∩A) (B:=D∩A) inter_subset_right inter_subset_right rank
  obtain ⟨v,vf,vo⟩ := exists_perm_within (U:=V) (A:=B\A) (B:=D\A) subset_union_left subset_union_right split
  have away (x : X) (hx : x∈A) : x∉V := fun h =>
    (mem_union.mp h).elim (fun o => (mem_sdiff.mp o).2 hx) (fun o => (mem_sdiff.mp o).2 hx)
  have protectA := preserved_support u A uf
  have fixA := fixed_image v A (fun x hx => vf x (away x hx))
  have fixI := fixed_image v (D∩A) (fun x hx => vf x (away x (mem_inter.mp hx).2))
  have fixO := fixed_image u (B\A) (fun x hx => uf x (mem_sdiff.mp hx).2)
  let g := u.trans v
  have compose (F : Finset X) : F.map g.toEmbedding=(F.map u.toEmbedding).map v.toEmbedding := by rw [map_map];rfl
  refine ⟨g,by rw [compose,protectA,fixA],?_⟩
  calc B.map g.toEmbedding = ((B\A)∪(B∩A)).map g.toEmbedding := by rw [sdiff_union_inter]
       _ = (D\A)∪(D∩A) := by rw [map_union,compose,compose,fixO,vo,ui,fixI]
       _ = D := sdiff_union_inter D A

theorem pair_orbit_iff (A B C D : Finset X) :
    (∃ g : Perm X,A.map g.toEmbedding=C ∧ B.map g.toEmbedding=D) ↔
      A.card=C.card ∧ B.card=D.card ∧ (B∩A).card=(D∩C).card := by
  constructor
  · rintro ⟨g,rfl,rfl⟩
    simp only [card_map,←map_inter,and_self]
  · rintro ⟨ac,bd,rank⟩
    obtain ⟨g,_,ga⟩ := exists_perm_within (U:=A∪C) (A:=A) (B:=C) subset_union_left subset_union_right ac
    have sizes : (B.map g.toEmbedding).card=D.card := by simpa only [card_map] using bd
    have same : ((B.map g.toEmbedding)∩C).card=(D∩C).card := by
      rw [←ga,←map_inter,card_map,ga];exact rank
    obtain ⟨u,fix,hit⟩ := pair_over_fixed sizes same
    refine ⟨g.trans u,?_,?_⟩
    · change A.map (g.toEmbedding.trans u.toEmbedding)=C
      rw [←map_map,ga,fix]
    · change B.map (g.toEmbedding.trans u.toEmbedding)=D
      rw [←map_map,hit]

#print axioms pair_over_fixed
#print axioms pair_orbit_iff
end Erdos722.GlobalOverlap
