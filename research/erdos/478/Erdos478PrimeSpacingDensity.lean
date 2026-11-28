import Erdos478PrimeSpacingCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A density criterion for simultaneous separation of factorial collisions -/
namespace Erdos478.PrimeSpacing
open Finset Real Filter Topology
open scoped Classical
noncomputable section

def exceptionalFraction (X : ℕ) (K S : ℕ → ℕ) : ℝ := ((exceptional X K S).card:ℝ)/X.primeCounting

/-- The Chebyshev denominator estimate also used by the notebook's theta density argument. -/
private theorem primes_lower : ∀ᶠ X : ℕ in atTop, log 2/2*(X:ℝ)≤X.primeCounting*log X := by
  have lt : 0<log 2 := log_pos (by norm_num)
  have little := Real.isLittleO_log_id_atTop.bound (show 0<log 2/4 by positivity)
  have shift : Tendsto (fun X : ℕ => (X:ℝ)+1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  filter_upwards [shift.eventually little,eventually_ge_atTop 2] with X he hx
  have x : (1:ℝ)<X := by exact_mod_cast hx
  have hp := Chebyshev.pi_ge X
  rw [div_le_iff₀ (log_pos x)] at hp
  simp only [id_eq,Real.norm_eq_abs] at he
  rw [abs_of_pos (by linarith : 0<(X:ℝ)+1)] at he
  linarith [le_abs_self (log ((X:ℝ)+1)),mul_le_mul_of_nonneg_left x.le lt.le]

private theorem normalize_count {b P X B c : ℝ} (x : 1<X) (bc : 0≤b) (cc : 0<c)
    (count : b*log X≤(sqrt X+1)*log X+2*B) (prime : c*X≤P*log X) :
    b/P ≤ (2*(log X/sqrt X)+2*(B/X))/c := by
  have xx : 0<X := by linarith
  have ll := log_pos x
  have ss := sqrt_pos.mpr xx
  have pp := pos_of_mul_pos_left ((mul_pos cc xx).trans_le prime) ll.le
  have one : 1≤sqrt X := (Real.one_le_sqrt).mpr x.le
  have low := mul_le_mul_of_nonneg_right (show sqrt X+1≤2*sqrt X by linarith) ll.le
  have norm : (log X/sqrt X)*X=sqrt X*log X := by
    calc
      _=(log X/sqrt X)*(sqrt X*sqrt X) := congrArg _ (Real.mul_self_sqrt xx.le).symm
      _=_ := by field_simp
  have norm' : B/X*X=B := div_mul_cancel₀ _ xx.ne'
  have norm₂ : (2*(log X/sqrt X)+2*(B/X))*X=2*sqrt X*log X+2*B := by
    nlinarith only [norm,norm']
  apply (div_le_div_iff₀ pp cc).mpr
  apply (le_of_mul_le_mul_right _ xx)
  calc
    b*c*X=b*(c*X) := by ring
    _≤b*(P*log X) := mul_le_mul_of_nonneg_left prime bc
    _=(b*log X)*P := by ring
    _≤(2*sqrt X*log X+2*B)*P := mul_le_mul_of_nonneg_right (count.trans (add_le_add low le_rfl)) pp.le
    _=(2*(log X/sqrt X)+2*(B/X))*P*X := by rw [←norm₂];ring

/-- A sublinear budget for the total logarithmic prime weight gives density zero. -/
theorem density_zero_of_count {f : ℕ → ℕ} {W : ℕ → ℝ}
    (bound : ∀ᶠ X : ℕ in atTop, (f X:ℝ)*log X≤(sqrt X+1)*log X+2*W X)
    (growth : Tendsto (fun X : ℕ => W X/X) atTop (𝓝 0)) :
    Tendsto (fun X => (f X:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  have decay : Tendsto (fun X : ℕ => log X/sqrt X) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : 0<(1/2:ℝ))).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have upper : Tendsto (fun X : ℕ =>
      (2*(log X/sqrt X)+2*(W X/X))/(log 2/2)) atTop (𝓝 0) := by
    simpa using ((decay.const_mul 2).add (growth.const_mul 2)).div_const (log 2/2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [primes_lower,bound,eventually_ge_atTop 2] with X pr boundX hx
    exact normalize_count (by exact_mod_cast hx) (Nat.cast_nonneg _) (by positivity)
      boundX pr

/-- The denominator counts all rational primes through X. At each exceptional prime
the event quantifies over every pair of starting indices. -/
theorem exceptional_density_zero {K S : ℕ → ℕ} (hk : Monotone K) (hs : Monotone S)
    (growth : Tendsto (fun X : ℕ => budget (K X) (S X)/X) atTop (𝓝 0)) :
    Tendsto (fun X => exceptionalFraction X K S) atTop (𝓝 0) :=
  density_zero_of_count ((eventually_ge_atTop 2).mono fun _ hx => count_budget hx hk hs) growth

#print axioms density_zero_of_count
#print axioms exceptionalFraction
#print axioms exceptional_density_zero
end
end Erdos478.PrimeSpacing
