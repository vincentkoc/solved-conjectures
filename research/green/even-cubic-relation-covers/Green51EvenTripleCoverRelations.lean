import Green51EvenFrobeniusCoverCriterion

/-! # the two coefficient identities for three graph sumsets -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem odd_three (S : Finset (Fin 3)) (odd : Odd S.card) : S = univ ∨ ∃ i, S = {i} := by
  revert S
  decide

theorem triple_coverage {m : ℕ} (dim : Module.finrank F K = m) (ev : Even m)
    (u b z : Fin 3 → K) (nu : ∀ i,u i ≠ 0) (e : ℕ) (room : 12+6*Nat.sqrt m ≤ m) :
    Covers u b z e ↔ (∑ i,(u i)⁻¹) = 0 ∧ (∑ i,b i/u i) = 0 := by
  classical
  have rank_le : Module.finrank F (modelMap u b).range ≤ 3 := by
    simpa using (Submodule.finrank_le (modelMap u b).range)
  rw [even_coverage dim ev u b z nu e (by omega)]
  constructor
  · rintro ⟨S,par,hr,hb⟩
    rcases odd_three S par with rfl | ⟨i,rfl⟩
    · exact ⟨hr,hb⟩
    · have bad : (u i)⁻¹ = 0 := by simpa using hr
      exact (inv_ne_zero (nu i) bad).elim
  · rintro ⟨hr,hb⟩
    exact ⟨univ,by decide,hr,hb⟩

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.odd_three
#print axioms Green51EvenRelationCovers.triple_coverage
