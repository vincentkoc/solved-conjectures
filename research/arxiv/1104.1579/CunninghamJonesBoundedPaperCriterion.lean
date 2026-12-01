import CunninghamJonesEffectiveDegreeTest
import CunninghamJonesGyoryNormalization

/-! The published Jones conjecture with elementary per-degree cutoffs from the corrected external estimate. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial Finset Height Real
open scoped Polynomial

theorem arch_input_mono {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {M N : ℕ}
    (s : ArchimedeanInput σ M) (le : M≤N) : ArchimedeanInput σ N := by
  intro u hu unit ne
  apply le_trans _ (s u hu unit ne)
  apply mul_le_mul_of_nonneg_right (neg_le_neg (by exact_mod_cast le))
  exact (by norm_num : (0:ℝ)≤1).trans (le_max_left ..)

theorem paper_iff_effective_degree_tests (N : ℕ→ℕ)
    (gyory : ∀ j,2≤j → ∃ σ : Tower j →+* ℂ,GyoryInput σ (N j)) :
    PaperConjecture ↔ ∀ j : ℕ,2≤j → ∀ t∈range (parameterCutoff j (N j+j.factorial)),
      Odd t → 3≤t → j≠t →
      Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) := by
  apply jones_conjecture_iff_bounded_tests (fun j=>N j+j.factorial)
  intro j hj
  obtain ⟨σ,est⟩:=gyory j hj
  exact ⟨σ,arch_input_mono (arch_input_of_gyory est) (Nat.add_le_add_left (tower_degree_le (by omega)) _)⟩

#print axioms paper_iff_effective_degree_tests
end CunninghamChain.JonesUnitEquations
