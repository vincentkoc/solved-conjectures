import Erdos722CompositumPencilSupports

/-! Relabelling the point set transports every walk and its point support. -/
namespace Erdos722.CompositumPencils
open Finset
variable {V W : Type*} (e : V ≃ W) (D : Finset (Finset V)) (C : Finset (Finset W))

def mapsBlocks := ∀ B∈D,B.map e.toEmbedding∈C

def pairMap (f : V × V) : W × W := (e f.1,e f.2)

theorem map_connected (h : mapsBlocks e D C) {t : V} {f g : V×V} (r : connected D t f g) :
    connected C (e t) (pairMap e f) (pairMap e g) := by
  have prop {k : V×V} (hk : properFrame t k) : properFrame (e t) (pairMap e k) :=
    ⟨e.injective.ne hk.1,e.injective.ne hk.2.1,e.injective.ne hk.2.2⟩
  induction r with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨hf,hg,B,hB,ht,ha,hb,hc,hd⟩ := hs
    exact ih.tail ⟨prop hf,prop hg,B.map e.toEmbedding,h B hB,mem_map_of_mem _ ht,
      mem_map_of_mem _ ha,mem_map_of_mem _ hb,mem_map_of_mem _ hc,mem_map_of_mem _ hd⟩

theorem inverse_maps (h : ∀ B,B∈D ↔ B.map e.toEmbedding∈C) : mapsBlocks e.symm C D := by
  intro A hA
  apply (h _).mpr
  have eq : (A.map e.symm.toEmbedding).map e.toEmbedding=A := e.finsetCongr.apply_symm_apply A
  rwa [eq]

variable [Fintype V] [Fintype W]

theorem support_forward (h : mapsBlocks e D C) (t : V) (f : V×V) {z : V} (hz : z∈support D t f) :
    e z∈support C (e t) (pairMap e f) := by
  rw [mem_support] at hz ⊢
  rcases hz with rfl|⟨g,reach,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_,map_connected e D C h reach,rfl⟩

theorem support_map (h : ∀ B,B∈D ↔ B.map e.toEmbedding∈C) (t : V) (f : V×V) :
    (support D t f).map e.toEmbedding=support C (e t) (pairMap e f) := by
  ext z
  obtain ⟨a,rfl⟩ := e.surjective z
  apply (mem_map' e.toEmbedding).trans
  refine ⟨support_forward e D C (fun B hb ↦ (h B).mp hb) t f,?_⟩
  intro hz
  have rev := support_forward e.symm C D (inverse_maps e D C h) (e t) (pairMap e f) hz
  simpa only [pairMap,e.symm_apply_apply,Prod.mk.eta] using rev

end Erdos722.CompositumPencils

#print axioms Erdos722.CompositumPencils.mapsBlocks
#print axioms Erdos722.CompositumPencils.pairMap
#print axioms Erdos722.CompositumPencils.map_connected
#print axioms Erdos722.CompositumPencils.inverse_maps
#print axioms Erdos722.CompositumPencils.support_forward
#print axioms Erdos722.CompositumPencils.support_map
