import Erdos722UniformRefinementBlocks

/-! # The exact marginal law of one part in a uniformly relabelled partition -/

open scoped Pointwise

open Finset Erdos722.BlockRefinements
open scoped Classical
namespace Green51PartitionFailure
variable {α : Type*} [DecidableEq α]

def relabel_cell (A : Finset α) (g : Equiv.Perm A) (C : Finset A) : Finset α :=
  (C.map g.symm.toEmbedding).map (Function.Embedding.subtype _)

noncomputable def perm_count (A : Finset α) (P : Equiv.Perm A → Prop) : ℕ :=
  (univ.filter P).card

theorem perm_count_cell (A : Finset α) (C : Finset A) (R : Finset α → Prop) :
    A.card.choose C.card * perm_count A (fun g => R (relabel_cell A g C)) =
    Fintype.card (Equiv.Perm A)*((A.powersetCard C.card).filter R).card := by
  classical
  let e : A ↪ α := Function.Embedding.subtype _
  let D := ((univ : Finset A).powersetCard C.card).filter fun B => R (B.map e)
  have uniform (B : Finset A) (h : B∈D) : B.card=C.card := (mem_powersetCard.mp (mem_filter.mp h).1).2
  have table : D.image (fun B => B.map e) = (A.powersetCard C.card).filter R := by
    ext B
    constructor
    · intro h
      obtain ⟨K,hK,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by rw [card_map,uniform K hK]⟩,(mem_filter.mp hK).2⟩
      rintro _ hx
      obtain ⟨x,_,rfl⟩ := mem_map.mp hx
      exact x.property
    · intro h
      obtain ⟨lev,yes⟩ := mem_filter.mp h
      obtain ⟨sub,size⟩ := mem_powersetCard.mp lev
      let K := B.subtype fun x => x∈A
      have img : K.map e=B := subtype_map_of_mem (fun x hx => sub hx)
      exact mem_image.mpr ⟨K,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [←card_map (f:=e),img,size]⟩,img.symm ▸ yes⟩,img⟩
  have cardD : D.card=((A.powersetCard C.card).filter R).card := by
    rw [←table,card_image_of_injective _ (map_injective e)]
  have iff' (g : Equiv.Perm A) : C∈transport g.toEmbedding D ↔ R (relabel_cell A g C) := by
    have undo (K : Finset A) : (K.map g.toEmbedding).map g.symm.toEmbedding=K := by ext x;simp
    have redo (K : Finset A) : (K.map g.symm.toEmbedding).map g.toEmbedding=K := by ext x;simp
    constructor
    · intro h
      obtain ⟨K,hK,eq'⟩ := mem_transport.mp h
      unfold relabel_cell
      rw [←eq',undo]
      exact (mem_filter.mp hK).2
    · intro yes
      exact mem_transport.mpr ⟨C.map g.symm.toEmbedding,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,card_map ..⟩,yes⟩,redo C⟩
  have hits' : hits D C=perm_count A (fun g => R (relabel_cell A g C)) := by
    simp [hits,perm_count,iff']
  simpa only [Fintype.card_coe,cardD,hits'] using hit_fraction D (C:=C) rfl uniform

end Green51PartitionFailure

#print axioms Green51PartitionFailure.relabel_cell
#print axioms Green51PartitionFailure.perm_count
#print axioms Green51PartitionFailure.perm_count_cell
