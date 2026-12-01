import Erdos478ScalarPeakMass
import Erdos478PeakDensityCodes

/-! The density at the highest total has a common positive factor and
an integer numerator encoding the entire sign vector. -/
namespace Erdos478.ScalarPeaks
open Finset Equiv FrobeniusCounts ParityResolved JacobiClasses
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I]

def baseMass (k : I → ℕ) : ℝ := ∏ i,2/((k i).factorial:ℝ)

theorem baseMass_pos (k : I → ℕ) : 0<baseMass k :=
  prod_pos (fun i _ ↦ div_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos _)))

theorem rowMass_code (k : I → ℕ) (s : I → ℤˣ) :
    rowMass k s=baseMass k*(peakCode k s:ℝ) := by
  have term (i : I) : extremeWeight (k i) (s i)=2/((k i).factorial:ℝ)*
      (if s i≠1 then ((k i).choose 2:ℝ) else 1) := by
    by_cases h : s i=1
    · simp [extremeWeight,h]
    · simp [extremeWeight,h]
      ring
  unfold rowMass baseMass peakCode oddSet
  push_cast
  rw [prod_filter,←prod_mul_distrib]
  exact prod_congr rfl (fun i _ ↦ term i)

theorem rowMass_injective [LinearOrder I] (k : I → ℕ) (pr : ∀ i,(k i).Prime) (odd : ∀ i,2<k i) (inc : StrictMono k) :
    Function.Injective (rowMass k) := by
  intro s t h
  rw [rowMass_code,rowMass_code] at h
  have eq := mul_left_cancel₀ (baseMass_pos k).ne' h
  exact peakCode_injective k pr odd inc (by exact_mod_cast eq)

#print axioms baseMass
#print axioms baseMass_pos
#print axioms rowMass_code
#print axioms rowMass_injective
end
end Erdos478.ScalarPeaks
