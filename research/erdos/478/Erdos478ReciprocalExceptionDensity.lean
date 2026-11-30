import Erdos478ReciprocalExceptionCount
import Erdos478SublinearCoefficientHeight
import Erdos478IntegralMeanCalibration
import Erdos478JointSpacingDensity

/-! At radius p^(1/(2s+2)), primes with a reciprocal resultant obstruction have relative density zero. -/
namespace Erdos478.ProjectiveErasures
open Finset Filter Real Topology DoublingErasures PrimeSpacing
open scoped Classical
noncomputable section

theorem reciprocal_exception_density_zero (s T : ℕ) :
    Tendsto (fun X => primeFraction X (fun p => ReciprocalException s T p (coefficientRoot (2*s+1) p))) atTop (𝓝 0) := by
  let t := 2*s+1
  obtain ⟨C,count⟩ := reciprocal_exception_prime_count s T
  let A := C*2^t
  let c := log 2/2
  have cp : 0<c := by dsimp [c];positivity
  have lim := (coefficient_volume_limit t).const_mul ((A:ℝ)/c)
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold primeFraction;positivity) _ lim
  filter_upwards [MaximalWindows.chebyshev_denominator,eventually_ge_atTop 2,
    (coefficient_root_grows t).eventually_ge_atTop 1,Nat.tendsto_primeCounting.eventually_gt_atTop 0]
    with X den big radiuspos pc
  let B := coefficientRoot t X
  let P := (Nat.primesLE X).filter (fun p => ReciprocalException s T p (coefficientRoot t p))
  have cnt : P.card≤A*B^t := by
    calc
      _≤C*(B+1)^t := by
        apply count
        intro p hp
        obtain ⟨pin,ex⟩ := mem_filter.mp hp
        obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pin
        have mono : coefficientRoot t p≤B := Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) (by positivity))
        exact ⟨pr,reciprocal_exception_mono mono ex⟩
      _≤C*(2*B)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change 1≤B at radiuspos;omega) _)
      _=A*B^t := by rw [mul_pow];exact (Nat.mul_assoc ..).symm
  have realbound : (P.card:ℝ)≤A*(B:ℝ)^t := by exact_mod_cast cnt
  have x : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have pcpos : (0:ℝ)<X.primeCounting := by exact_mod_cast pc
  have ll : 0≤log (X:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1≤X))
  change (P.card:ℝ)/X.primeCounting ≤ A/c*(((B:ℝ)^t)*log X/X)
  rw [div_mul_div_comm,div_le_div_iff₀ pcpos (mul_pos cp x)]
  calc
    _≤P.card*(X.primeCounting*log (X:ℝ)) := mul_le_mul_of_nonneg_left den (Nat.cast_nonneg _)
    _≤(A*(B:ℝ)^t)*(X.primeCounting*log (X:ℝ)) := mul_le_mul_of_nonneg_right realbound (mul_nonneg pcpos.le ll)
    _=_ := by ring

#print axioms reciprocal_exception_density_zero
end
end Erdos478.ProjectiveErasures
