import Erdos722CriticalExtensionBudget

/-! Complete a prescribed labelling with no additional common blocks in the critical case. -/
namespace Erdos722.CriticalPrescriptions
open Finset Equiv PrescribedPacking
noncomputable section

theorem critical_completion {v t : ℕ} {D K : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : K.IsBlockDesign t (2*t)) (ht : 0 < t)
    (U : Finset (Fin v)) (f : Perm (Fin v)) (big : 16*t^2 ≤ v) (room : 8*U.card*(2*t) ≤ v)
    (slack : 4*packingFactor (2*t)*((t-1)*U.card+U.card.choose t) < v) :
    ∃ g : Perm (Fin v), (∀ x ∈ U, g x = f x) ∧
      ∀ B ∈ D, (B.map g.toEmbedding ∈ K ↔ B ⊆ U ∧ B.map f.toEmbedding ∈ K) := by
  classical
  have mass := card_pos.mpr ⟨f,extension_self U f⟩
  have strict := (critical_bad_budget d e ht U f big room).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega : 3*v+4*packingFactor (2*t)*((t-1)*U.card+U.card.choose t) < 4*v) mass)
  obtain ⟨g,hit,good⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left strict)
  have same := mem_extensions.mp hit
  refine ⟨g,same,?_⟩
  intro B mem
  have agree (sub : B ⊆ U) : B.map g.toEmbedding = B.map f.toEmbedding := by
    rw [map_eq_image,map_eq_image]
    exact image_congr fun x hx => same x (sub hx)
  constructor
  · intro inK
    have sub : B ⊆ U := by
      by_contra out
      exact good (mem_filter.mpr ⟨hit,B,mem,out,inK⟩)
    exact ⟨sub,agree sub ▸ inK⟩
  · rintro ⟨sub,inK⟩
    rwa [agree sub]

#print axioms critical_completion
end
end Erdos722.CriticalPrescriptions
