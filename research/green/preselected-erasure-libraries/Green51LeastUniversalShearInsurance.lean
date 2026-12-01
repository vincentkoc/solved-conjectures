import Green51ShearLibraryInsurance

/-! # The coordinate basis tests the least length for universal span preservation -/

open scoped Pointwise

open Green51FibreBalance Green51ShearErasureCodes Green51ShortErasureBudgets
open Green51FixedErasureRedundancy
open scoped Classical

namespace Green51ShearLibraryInsurance

noncomputable def bitsBasis (s : ℕ) : Fin s → Bits s := Pi.basisFun F (Fin s)

theorem canonical_synthesis (s : ℕ) (x : Bits s) : syndrome (bitsBasis s) x = x := by
  classical
  simp only [syndrome,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  exact (Pi.basisFun F (Fin s)).sum_repr x

theorem unit_test_iff {s n d : ℕ} (A : Fin n → Bits s) :
    (∀ D : Finset (Fin n),D.card ≤ d →
      Submodule.span F (Set.range (erase (fun j => syndrome (bitsBasis s) (A j)) D)) =
        Submodule.span F (Set.range (bitsBasis s))) ↔ codeDistanceAbove A d := by
  have top : Submodule.span F (Set.range (bitsBasis s))=⊤ := (Pi.basisFun F (Fin s)).span_eq
  simp only [canonical_synthesis,top]
  exact survives_iff A d

theorem least_uniform_length (s d : ℕ) :
    sInf {n : ℕ | ∃ A : Fin n → Bits s,∀ (B : Fin s → Bits s)
      (D : Finset (Fin n)),D.card ≤ d →
        Submodule.span F (Set.range (erase (fun j => syndrome B (A j)) D)) =
          Submodule.span F (Set.range B)} = width s d := by
  apply congrArg sInf
  ext n
  constructor
  · rintro ⟨A,all⟩
    exact ⟨A,(unit_test_iff A).mp (all (bitsBasis s))⟩
  · rintro ⟨A,good⟩
    exact ⟨A,fun B D h => protected_span B good D h⟩

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.bitsBasis
#print axioms Green51ShearLibraryInsurance.canonical_synthesis
#print axioms Green51ShearLibraryInsurance.unit_test_iff
#print axioms Green51ShearLibraryInsurance.least_uniform_length
