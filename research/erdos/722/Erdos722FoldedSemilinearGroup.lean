import Erdos722UnfoldedHoleAutomorphisms

/-! The full unlabelled automorphism group of the reciprocal cover in orders at least sixteen. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

omit [DecidableEq K] in
theorem semiaffine_transport {e : Equiv.Perm K} (he : semiaffine e) (t : OnePoint K) (B : Finset K) :
    B.map e.toEmbedding∈row (extendedPoints e t) ↔ B∈row t := by
  obtain ⟨a,b,σ,ha,h⟩ := he
  have eq : e=σ.toEquiv.trans (affinePerm a b ha) := Equiv.ext h
  subst e
  have emb : (σ.toEquiv.trans (affinePerm a b ha)).toEmbedding =
      σ.toEquiv.toEmbedding.trans (affinePerm a b ha).toEmbedding := by ext; rfl
  have index : extendedPoints (σ.toEquiv.trans (affinePerm a b ha)) t =
      extendedPoints (affinePerm a b ha) (extendedPoints σ.toEquiv t) := by cases t <;> rfl
  rw [emb,←map_map,index]
  exact (affine_transport (extendedPoints σ.toEquiv t) _ a b ha).trans (field_row σ t B)

/-- A specified matched pole in addition to the affine row already determines the point map. -/
theorem two_row_iff (e : Equiv.Perm K) (t : K) :
    (carriesRow e ∞ ∞ ∧ carriesRow e (↑t) (↑(e t))) ↔ semiaffine e := by
  refine ⟨fun h ↦ semiaffine_of_two_rows e t h.1 h.2,fun h ↦ ⟨?_,?_⟩⟩
  · exact fun B hB ↦ (semiaffine_transport h ∞ B).mpr hB
  · exact fun B hB ↦ (semiaffine_transport h (↑t) B).mpr hB

/-- The family initially carries no names on its rows. For binary fields of order
at least sixteen, its point permutations are exactly the affine semilinear maps. -/
theorem unlabelled_cover_iff (hq : 11≤Fintype.card K) (e : Equiv.Perm K) :
    mapsCover e ↔ ∃ (a b : K) (σ : K ≃+* K),a≠0 ∧ ∀ x,e x=a*σ x+b := by
  change mapsCover e ↔ semiaffine e
  rw [mapsCover_iff hq]
  constructor
  · intro h
    exact semiaffine_of_two_rows e 0 (fun B hb ↦ (h ∞ B).mpr hb)
      (fun B hb ↦ (h (↑(0:K)) B).mpr hb)
  · exact semiaffine_transport

#print axioms semiaffine_transport
#print axioms two_row_iff
#print axioms unlabelled_cover_iff
end Erdos722.FoldedSystems
