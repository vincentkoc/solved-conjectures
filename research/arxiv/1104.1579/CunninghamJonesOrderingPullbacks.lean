import CunninghamJonesRadicalSubstitution
import CunninghamJonesResolventDegreeTest

/-! A single bounded integer separates every power pullback of the Jones splitting field. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial JonesOrdering
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def orderingFamily (n M : ℕ) := resolvent n M (monicJonesFamily n)

theorem first_coefficient_embedding : Function.Injective (coefficientCover K 1) := by
  have eq : raiseParameter K 1=Polynomial.mapRingHom (algebraMap ℚ K) := by
    ext q <;> simp [raiseParameter]
  rw [coefficientCover,eq]
  exact (RatFunc.algebraMap_injective K).comp (Polynomial.map_injective _ (algebraMap ℚ K).injective)

theorem covered_ordering (n M d : ℕ) :
    rationalFibre K d (orderingFamily n M)=resolvent n M (normalizedPullback K n d) := by
  rw [rationalFibre,orderingFamily,resolvent_map,←monicFamily_as_cover]
  rfl

theorem ordering_pullback_certificate [IsAlgClosed K] {n : ℕ} (hn : 1<n) :
    ∃ M≤n*(n.factorial)^2, (orderingFamily n M).Monic ∧ (orderingFamily n M).natDegree=n.factorial ∧
      ∀ d : ℕ, 0<d → Irreducible ((orderingFamily n M).map (raiseParameter K d)) := by
  have shape := normalized_pullback_shape (K:=K) hn (by decide : 0<1)
  obtain ⟨M,bound,sep,mon,deg⟩ := exists_separable_ordering shape.1 shape.2.1 shape.2.2 (by omega)
  let R := orderingFamily n M
  have asOne : rationalFibre K 1 R=resolvent n M (normalizedPullback K n 1) := covered_ordering ..
  have monic : R.Monic := (first_coefficient_embedding (K:=K)).monic_map_iff.mpr (by
    change (rationalFibre K 1 R).Monic
    rwa [asOne])
  have degree : R.natDegree=n.factorial := by
    rw [←monic.natDegree_map (coefficientCover K 1)]
    change (rationalFibre K 1 R).natDegree=_
    rwa [asOne]
  refine ⟨M,bound,monic,degree,?_⟩
  intro d hd
  have atOne : (rationalFibre K 1 R).Separable := asOne ▸ sep
  have atD := atOne.map (f:=(powerHom K d hd).toRingHom)
  rw [rationalFibre_power,show rationalFibre K d R=_ from covered_ordering n M d] at atD
  have curr := normalized_pullback_shape (K:=K) hn hd
  have irr := (resolvent_test curr.1 curr.2.1 curr.2.2 M atD).mpr (jones_toric_splitting_degree hn hd)
  apply ((monic.map (raiseParameter K d)).irreducible_iff_irreducible_map_fraction_map (K:=RatFunc K)).mpr
  rw [Polynomial.map_map]
  change Irreducible (rationalFibre K d (orderingFamily n M))
  rwa [covered_ordering]

#print axioms first_coefficient_embedding
#print axioms ordering_pullback_certificate
end
end CunninghamChain.JonesMonodromy
