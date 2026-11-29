import Erdos722IndependentBlockRefinements

/-! # Transport a Steiner design onto a master block along a point embedding -/
namespace Erdos722.BlockRefinements
open Finset
noncomputable section
variable {X V : Type*}

/-- Retain the common ambient representation of every transported block. -/
def transport (e : X ↪ V) (F : Finset (Finset X)) : Finset (Finset V) :=
  F.map (mapEmbedding e).toEmbedding

theorem mem_transport {e : X ↪ V} {F : Finset (Finset X)} {C : Finset V} :
    C∈transport e F ↔ ∃ B∈F,B.map e=C := by
  simp [transport,mapEmbedding_apply]

@[simp] theorem card_transport (e : X ↪ V) (F : Finset (Finset X)) :
    (transport e F).card=F.card := card_map ..

theorem map_preimage [DecidableEq V] [Fintype X] (e : X ↪ V) (T : Finset V) (sub : T⊆univ.map e) :
    (univ.filter fun x => e x ∈ T).map e=T := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,_,rfl⟩ := mem_map.mp (sub hy)
    exact mem_map.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩

theorem transport_local [Fintype X] (e : X ↪ V) {F : Finset (Finset X)} {t k : ℕ}
    (h : F.IsBlockDesign t k) : Local (univ.map e) (transport e F) t k := by
  classical
  constructor
  · intro C hC
    obtain ⟨B,hB,rfl⟩ := mem_transport.mp hC
    exact ⟨map_subset_map.mpr (subset_univ _),by rw [card_map,h.1 B hB]⟩
  · intro T sub ht
    let S := univ.filter fun x => e x∈T
    have eq : S.map e=T := map_preimage e T sub
    have hs : S.card=t := by rw [←card_map (f:=e),eq,ht]
    obtain ⟨B,⟨hb,sb⟩,one⟩ := h.2 S hs
    refine ⟨B.map e,⟨mem_transport.mpr ⟨B,hb,rfl⟩,eq ▸ map_subset_map.mpr sb⟩,?_⟩
    rintro C ⟨hC,tC⟩
    obtain ⟨D,hD,rfl⟩ := mem_transport.mp hC
    exact congrArg (map e) (one D ⟨hD,map_subset_map.mp (eq.symm ▸ tC)⟩)

variable {m : ℕ}
def carrierEmbedding (P : Finset V) (h : P.card=m) : Fin m ↪ V :=
  (Fintype.equivFinOfCardEq (by simpa using h : Fintype.card P=m)).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem carrier_image (P : Finset V) (h : P.card=m) (g : Equiv.Perm (Fin m)) :
    univ.map (g.toEmbedding.trans (carrierEmbedding P h))=P := by
  let e := Fintype.equivFinOfCardEq (by simpa using h : Fintype.card P=m)
  ext x
  constructor
  · intro hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact (e.symm (g a)).property
  · intro hx
    refine mem_map.mpr ⟨g.symm (e ⟨x,hx⟩),mem_univ _,?_⟩
    change (e.symm (g (g.symm (e ⟨x,hx⟩)))).val=x
    simp

theorem local_relabelling (P : Finset V) (h : P.card=m) (g : Equiv.Perm (Fin m))
    {F : Finset (Finset (Fin m))} {t k : ℕ} (design : F.IsBlockDesign t k) :
    Local P (transport (g.toEmbedding.trans (carrierEmbedding P h)) F) t k := by
  simpa only [carrier_image] using transport_local (g.toEmbedding.trans (carrierEmbedding P h)) design

#print axioms transport_local
#print axioms local_relabelling
end
end Erdos722.BlockRefinements
