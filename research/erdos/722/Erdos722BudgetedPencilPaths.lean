import Erdos722PencilSupportTransport

/-! The cost of an edge counts a change of the first point of the ordered pair.
A path may reparametrize its direction at the current first point for free. -/
namespace Erdos722.PencilDistances
open Finset CompositumPencils
variable {V W : Type*}

inductive Within (D : Finset (Finset V)) (t : V) (f : V × V) : ℕ → V × V → Prop
  | refl : Within D t f 0 f
  | pivot {n g h} : Within D t f n g → pencilStep D t g h → g.1=h.1 → Within D t f n h
  | move {n g h} : Within D t f n g → pencilStep D t g h → Within D t f (n+1) h
  | relax {n g} : Within D t f n g → Within D t f (n+1) g

theorem Within.append {D : Finset (Finset V)} {t : V} {f g h : V × V} {m n : ℕ}
    (a : Within D t f m g) (b : Within D t g n h) : Within D t f (m+n) h := by
  induction b with
  | refl => exact a
  | pivot _ s e ih => exact ih.pivot s e
  | move _ s ih => exact ih.move s
  | relax _ ih => exact ih.relax

theorem map_step (e : V ≃ W) (D : Finset (Finset V)) (C : Finset (Finset W))
    (hc : mapsBlocks e D C) {t : V} {f g : V × V} (s : pencilStep D t f g) :
    pencilStep C (e t) (pairMap e f) (pairMap e g) := by
  have prop {k : V × V} (h : properFrame t k) : properFrame (e t) (pairMap e k) :=
    ⟨e.injective.ne h.1,e.injective.ne h.2.1,e.injective.ne h.2.2⟩
  obtain ⟨hf,hg,B,hB,ht,ha,hb,hc',hd⟩ := s
  exact ⟨prop hf,prop hg,B.map e.toEmbedding,hc B hB,mem_map_of_mem _ ht,
    mem_map_of_mem _ ha,mem_map_of_mem _ hb,mem_map_of_mem _ hc',mem_map_of_mem _ hd⟩

theorem Within.map (e : V ≃ W) {D : Finset (Finset V)} {C : Finset (Finset W)}
    (hc : mapsBlocks e D C) {t : V} {f g : V × V} {n : ℕ} (a : Within D t f n g) :
    Within C (e t) (pairMap e f) n (pairMap e g) := by
  induction a with
  | refl => exact .refl
  | pivot _ s eq ih => exact ih.pivot (map_step e D C hc s) (congrArg e eq)
  | move _ s ih => exact ih.move (map_step e D C hc s)
  | relax _ ih => exact ih.relax

theorem relabel_iff (e : V ≃ W) {D : Finset (Finset V)} {C : Finset (Finset W)}
    (h : ∀ B,B∈D ↔ B.map e.toEmbedding∈C) (t : V) (f g : V × V) (n : ℕ) :
    Within D t f n g ↔ Within C (e t) (pairMap e f) n (pairMap e g) := by
  refine ⟨fun a ↦ a.map e (fun B hb ↦ (h B).mp hb),?_⟩
  intro a
  simpa only [pairMap,e.symm_apply_apply,Prod.mk.eta] using a.map e.symm (inverse_maps e D C h)

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.Within
#print axioms Erdos722.PencilDistances.Within.append
#print axioms Erdos722.PencilDistances.map_step
#print axioms Erdos722.PencilDistances.Within.map
#print axioms Erdos722.PencilDistances.relabel_iff
