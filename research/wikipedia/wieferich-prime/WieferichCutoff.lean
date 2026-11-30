import WieferichMassUpper
import WieferichFiniteDeviations

/-! Fourth-root cutoff and uniform concentration of the prime count over positive bases. -/
namespace WieferichPrime.BaseDensity
open Finset Real

def cut (N : ℕ) := N.sqrt.sqrt

theorem cut_bounds (N : ℕ) : (cut N)^4 ≤ N ∧ N < (cut N+1)^4 := by
  have h1 := Nat.sqrt_le' N
  have h2 := Nat.sqrt_le' N.sqrt
  have h3 := Nat.lt_succ_sqrt' N
  have h4 := Nat.lt_succ_sqrt' N.sqrt
  have low := (Nat.pow_le_pow_left h2 2).trans h1
  have high := h3.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt h4) 2)
  simpa only [cut,←pow_mul,Nat.reduceMul,Nat.succ_eq_add_one] using And.intro low high

noncomputable def errorConstant : ℝ := 3 + log 4 + log 12

theorem cut_mean {N : ℕ} (hN : 16 ≤ N) :
    |mass (cut N).primesLE - log (log N)| ≤ errorConstant := by
  let Y := cut N
  have hY : 2 ≤ Y := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (by simpa using hN))
  have yn : Y ≤ N := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  have yp : 1 < (Y:ℝ) := by exact_mod_cast (show 1<Y by omega)
  have yl := log_pos yp
  have up := mass_upper hY
  have mon := Real.log_le_log yl (Real.log_le_log (by positivity) (show (Y:ℝ)≤N by exact_mod_cast yn))
  have low := mass_lower (show 1≤Y by omega)
  have big : (N:ℝ) < ((Y:ℝ)+1)^4 := by exact_mod_cast (cut_bounds N).2
  have np : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have outer := Real.log_le_log (log_pos np) (Real.log_le_log (by positivity) big.le)
  rw [Real.log_pow,Real.log_mul (by norm_num) (ne_of_gt (log_pos (show 1 < (Y:ℝ)+1 by linarith)))] at outer
  change |mass Y.primesLE - _| ≤ _
  rw [abs_le]
  unfold errorConstant
  have l4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have l12 : 0 ≤ log 12 := log_nonneg (by norm_num)
  norm_num at outer
  constructor <;> linarith

theorem cut_variance {N : ℕ} (hN : 1 ≤ N) (A : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ((deviations A N (cut N).primesLE D).card : ℝ)*D^2 ≤
      N*(mass (cut N).primesLE + 5) := by
  let S := (cut N).primesLE
  have b := finite_deviations A N S (fun p hp => (Nat.mem_primesLE.mp hp).2) hD
  have c := classes_bound (cut N)
  have nn : 0 ≤ classes S := by unfold classes; positivity
  have c2 := pow_le_pow_left₀ nn c 2
  have low : ((cut N):ℝ)^4 ≤ N := by exact_mod_cast (cut_bounds N).1
  rw [←pow_mul] at c2
  have sq : classes S ^2 ≤ N := c2.trans low
  have le : classes S ≤ N := by
    by_cases h : classes S ≤ 1
    · exact h.trans (by exact_mod_cast hN)
    · nlinarith [mul_nonneg nn (show 0 ≤ classes S-1 by linarith)]
  change _ ≤ (N:ℝ)*(mass S+5)
  nlinarith only [b,sq,le]

#print axioms WieferichPrime.BaseDensity.cut_bounds
#print axioms WieferichPrime.BaseDensity.cut_mean
#print axioms WieferichPrime.BaseDensity.cut_variance
end WieferichPrime.BaseDensity
