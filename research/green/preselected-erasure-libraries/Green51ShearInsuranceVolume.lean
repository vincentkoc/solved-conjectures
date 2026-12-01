import Green51LeastRobustShearLibrary
import Green51TraceBallEntropyRate
import Green51ResilientCorrectionThreshold

/-! # A finite length bound from the binary Hamming ball -/

open scoped Pointwise

open Finset Green51FibreBalance Green51ShearErasureCodes Green51ShortErasureBudgets
open Green51FixedErasureRedundancy Green51LabelledCoverPaths Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51ShearLibraryInsurance

theorem volume_mono_length {n m : ℕ} (d : ℕ) (le : n ≤ m) : volume n d ≤ volume m d :=
  Finset.sum_le_sum fun j _ => Nat.choose_le_choose j le

theorem volume_feasible {s n d : ℕ} (hs : 0 < s)
    (small : (2^s-1)*volume n d < 2^n) : feasible n s d := by
  classical
  by_contra none
  have impossible (A : Fin n → Bits s) : ¬codeDistanceAbove A d := fun h => none ⟨A,h⟩
  have zero : success s n d = 0 := by
    simp [success,event_mean,impossible,finite_mean]
  have low := (success_bounds s n d hs).1
  rw [zero] at low
  have real_lt : ((2^s-1:ℕ):ℝ)*(volume n d:ℝ) < (2:ℝ)^n := by exact_mod_cast small
  have lt : meanLow s n d < 1 := by
    rw [meanLow,binomial_mass,←mul_div_assoc,div_lt_one (by positivity)]
    exact real_lt
  linarith

def overhead (s d : ℕ) := Nat.log 2 (volume (2*s) d)+1

theorem blind_width_bound {s d : ℕ} (pos : 0 < s) (room : overhead s d ≤ s) :
    width s d ≤ s+overhead s d := by
  apply width_le (volume_feasible pos ?_)
  have vol := volume_mono_length d (show s+overhead s d ≤ 2*s by omega)
  have strict : volume (2*s) d < 2^overhead s d := Nat.lt_pow_succ_log_self (by decide) _
  calc
    (2^s-1)*volume (s+overhead s d) d ≤ 2^s*volume (2*s) d := Nat.mul_le_mul (Nat.sub_le _ _) vol
    _ < 2^s*2^overhead s d := Nat.mul_lt_mul_of_pos_left strict (by positivity)
    _ = _ := (pow_add _ _ _).symm

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.volume_mono_length
#print axioms Green51ShearLibraryInsurance.volume_feasible
#print axioms Green51ShearLibraryInsurance.overhead
#print axioms Green51ShearLibraryInsurance.blind_width_bound
