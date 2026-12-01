import Green51LeastRobustShearLibrary

/-! # Preserving the span of preselected shears after arbitrary erasures -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShearErasureCodes Green51ShortErasureBudgets
open scoped Classical BigOperators

namespace Green51ShearLibraryInsurance

variable {V : Type*} [AddCommGroup V] [Module F V] {s n d : ℕ}

theorem range_syndrome (B : Fin s → V) :
    LinearMap.range (syndrome B) = Submodule.span F (Set.range B) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    simp only [syndrome, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨(wordSet s).symm {i},?_⟩
    simpa using syndrome_word B {i}

theorem protected_span (B : Fin s → V) {A : Fin n → Bits s} (dist : codeDistanceAbove A d)
    (D : Finset (Fin n)) (small : D.card ≤ d) :
    Submodule.span F (Set.range (erase (fun j => syndrome B (A j)) D)) =
      Submodule.span F (Set.range B) := by
  classical
  have spans := (survives_iff A d).mpr dist D small
  have eq : erase (fun j => syndrome B (A j)) D = (syndrome B) ∘ erase A D := by
    funext j
    by_cases h : j∈D <;> simp [Green51ShearErasureCodes.erase,h,Function.comp_def]
  rw [eq,Set.range_comp,←Submodule.map_span,spans,Submodule.map_top,range_syndrome]

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.range_syndrome
#print axioms Green51ShearLibraryInsurance.protected_span
