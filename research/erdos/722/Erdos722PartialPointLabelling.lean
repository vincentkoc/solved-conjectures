import Erdos722PrescribedPackingBound
import Mathlib.Data.Fintype.Sum

/-! The completion theorem for an arbitrary injective partial point labelling. -/
namespace Erdos722.PrescribedPacking
open Finset Equiv
noncomputable section

theorem complete_partial_labelling {v t k : ℕ} {D K : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (target : K.IsBlockDesign t k)
    (U : Finset (Fin v)) (label : Fin v → Fin v) (inj : Set.InjOn label U)
    (room : 2*U.card≤v) (large : 4*k≤v) (gap : 2*t<k) (slack : packingFactor k*(t+U.card.choose t)<v) :
    ∃ g : Perm (Fin v), (∀ x∈U,g x=label x) ∧
      ∀ B∈D,(B.map g.toEmbedding∈K ↔ B⊆U ∧ B.image label∈K) := by
  classical
  obtain ⟨e,agree⟩ := exists_equiv_extend_of_card_eq (s:=U) (t:=(univ : Finset (Fin v)))
    (by simp) (subset_univ (U.image label)) inj
  let drop : (univ : Finset (Fin v)) ≃ Fin v :=
    ⟨Subtype.val,fun x => ⟨x,mem_univ x⟩,fun _ => rfl,fun _ => rfl⟩
  let f : Perm (Fin v) := e.trans drop
  have same (x) (hx : x∈U) : f x=label x := agree x hx
  obtain ⟨g,hg,overlap⟩ := extend_prescribed_points design target U f room large gap slack
  refine ⟨g,fun x hx => (hg x hx).trans (same x hx),?_⟩
  intro B mem
  rw [overlap B mem]
  apply and_congr_right
  intro sub
  have eq : B.map f.toEmbedding=B.image label := by
    rw [map_eq_image]
    exact image_congr fun x hx => same x (sub hx)
  rw [eq]

#print axioms complete_partial_labelling
end
end Erdos722.PrescribedPacking
