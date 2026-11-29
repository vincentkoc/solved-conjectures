import Erdos722CarrierSupportedOverlap
import Erdos722CubicPackingBudget
import Mathlib.Data.Nat.Choose.Bounds

/-! # Polynomial ceiling at the critical density for every carrier-supported five-point system -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem cubic_critical_ceiling {q : ℕ} (hq : 6≤q) (M : Model (Fin (q^3+1)) 3 5 (q+1))
    (F : Finset (Finset (Finset (Fin (q^3+1)))))
    (supported : ∀ H∈F,H.IsBlockDesign 3 5 ∧ H⊆M.pool)
    (cap : ∀ H∈F,∀ K∈F,H≠K → ((H∩K).card:ℝ)≤2/(((q:ℝ)-2)*((q:ℝ)-3))*H.card) :
    F.card≤2*(q^6+q^4+q^2)*(q+1)^5 := by
  have size := cubic_master_count (by omega : 4≤q) M
  have pos : 0<M.master.card := by rw [size];positivity
  have hi := (density_bounds hq M).2
  have proper : M.fraction<1 := by linarith
  have b := M.supported_critical F (by omega) pos proper supported
    (fun H h K k ne => by rw [moving_density (by omega : 4≤q) M];exact cap H h K k ne)
  have a : (F.card:ℝ)/2≤F.card*(1-M.fraction) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [M.pool_card,size] at b
  have c : (F.card:ℝ)≤2*((q^6+q^4+q^2)*(q+1).choose 5:ℕ) := by linarith only [a,b]
  have n : F.card≤2*((q^6+q^4+q^2)*(q+1).choose 5) := by exact_mod_cast c
  calc _ ≤ _ := n
       _ ≤ _ := by rw [mul_assoc];gcongr;exact Nat.choose_le_pow _ _

#print axioms cubic_critical_ceiling
end
end Erdos722.BlockRefinements
