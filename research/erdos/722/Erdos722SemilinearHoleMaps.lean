import Erdos722BinaryHoleAutomorphisms

/-! Semilinear maps preserve the complete hole relation. -/

namespace Erdos722.HoleGeometry
open Matrix OnePoint Finset
variable {K : Type*} [Field K]

/-- Extend a field automorphism over the point at infinity. -/
def fieldLift (e : K ≃+* K) : Equiv.Perm (OnePoint K) := e.toEquiv.optionCongr

@[simp] theorem fieldLift_infty (e : K ≃+* K) : fieldLift e ∞ = ∞ := rfl
@[simp] theorem fieldLift_finite (e : K ≃+* K) (a : K) :
    fieldLift e (↑a : OnePoint K) = ↑(e a) := rfl

theorem coord_fieldLift (e : K ≃+* K) (x : OnePoint K) : coord (fieldLift e x) = e (coord x) := by
  cases x with
  | infty => exact (map_zero e).symm
  | coe a => rfl

theorem flat_fieldLift (e : K ≃+* K) {B : Finset (OnePoint K)} (h : flat B) :
    flat (B.map (fieldLift e).toEmbedding) := by
  obtain ⟨hout,hc,hs⟩ := h
  refine ⟨fun hz ↦ hout ((mem_map' _).mp (show (fieldLift e).toEmbedding ∞ ∈ _ from hz)),
    (card_map _).trans hc, ?_⟩
  rw [sum_map]
  change ∑ x ∈ B, coord (fieldLift e x) = 0
  simp only [coord_fieldLift, ← map_sum, hs, map_zero]

variable [DecidableEq K]

theorem fieldLift_smul (e : K ≃+* K) (g : GL (Fin 2) K) (x : OnePoint K) :
    fieldLift e (g • x) = (g.map e.toRingHom) • fieldLift e x := by
  exact map_smul e.toRingHom g x

theorem fieldLift_move (e : K ≃+* K) (g : GL (Fin 2) K) (B : Finset (OnePoint K)) :
    (move g B).map (fieldLift e).toEmbedding = move (g.map e.toRingHom) (B.map (fieldLift e).toEmbedding) := by
  rw [move, move, Finset.map_map, Finset.map_map]
  congr 1
  ext x
  exact fieldLift_smul e g x

private theorem centered_fieldLift (e : K ≃+* K) {t : OnePoint K} {B : Finset (OnePoint K)}
    (h : centered t B) : centered (fieldLift e t) (B.map (fieldLift e).toEmbedding) := by
  obtain ⟨g,ht,hb⟩ := h
  refine ⟨g.map e.toRingHom, ?_, ?_⟩
  · rw [← fieldLift_smul, ht, fieldLift_infty]
  · rw [← fieldLift_move]
    exact flat_fieldLift e hb

theorem preserves_fieldLift (e : K ≃+* K) : preservesHoles (fieldLift e) := by
  intro t B
  refine ⟨fun hh ↦ ?_, centered_fieldLift e⟩
  have hb := centered_fieldLift e.symm hh
  have hl (x : OnePoint K) : fieldLift e.symm (fieldLift e x) = x := by
    cases x with
    | infty => rfl
    | coe a => simp
  have emb : (fieldLift e).toEmbedding.trans (fieldLift e.symm).toEmbedding = Function.Embedding.refl _ := by
    ext x
    exact hl x
  simpa only [hl, Finset.map_map, emb, Finset.map_refl] using hb

#print axioms fieldLift_move
#print axioms preserves_fieldLift
end Erdos722.HoleGeometry
