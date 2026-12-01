import Green51FrobeniusPairedTraceRelations

/-! # coefficient coordinates and the number of ordered distinct leading terms -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

noncomputable def shearCoordinates : (Kˣ×K) ≃ (Kˣ×K) where
  toFun x := (x.1⁻¹, x.2/(x.1:K))
  invFun x := (x.1⁻¹, x.2/(x.1:K))
  left_inv x := by
    ext <;> simp [div_div_eq_mul_div,Units.ne_zero]
  right_inv x := by
    ext <;> simp [div_div_eq_mul_div,Units.ne_zero]

def distinctLeading (K : Type*) [Field K] := {p : Kˣ×Kˣ // p.1 ≠ p.2}

noncomputable instance : Fintype (distinctLeading K) := inferInstanceAs (Fintype {p : Kˣ×Kˣ // p.1 ≠ p.2})

noncomputable def orderedLeading : distinctLeading K ≃ ((u : Kˣ) × {v : Kˣ // v ≠ u}) where
  toFun p := ⟨p.val.1, p.val.2, Ne.symm p.property⟩
  invFun p := ⟨(p.1,p.2.val), Ne.symm p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem distinct_count : Fintype.card (distinctLeading K) = (Fintype.card K-1)*(Fintype.card K-2) := by
  rw [Fintype.card_congr (orderedLeading (K := K)), Fintype.card_sigma]
  simp [Fintype.card_subtype_compl,Fintype.card_units,Nat.sub_sub]

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.distinct_count
