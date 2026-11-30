import Erdos478SparseExceptionCount
import Erdos478SublinearCoefficientHeight
import Erdos478IntegralMeanCalibration
import Erdos478JointSpacingDensity

/-! A polynomial count in the row height gives relative prime density zero at its calibrated radius. -/
namespace Erdos478.SparseCoordinates
open Finset Filter Real Topology DoublingErasures PrimeSpacing
open scoped Classical
noncomputable section

theorem height_exception_density (t : ℕ) (E : ℕ → ℕ → Prop)
    (monoE : ∀ {p B B'},B≤B' → E p B → E p B')
    (finiteBound : ∃ C : ℕ,∀ B (P : Finset ℕ),(∀ p∈P,p.Prime ∧ E p B) → P.card≤C*(B+1)^t) :
    Tendsto (fun X => primeFraction X (fun p => E p (coefficientRoot t p))) atTop (𝓝 0) := by
  obtain ⟨C,count⟩ := finiteBound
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
  let P := (Nat.primesLE X).filter (fun p => E p (coefficientRoot t p))
  have cnt : P.card≤A*B^t := by
    calc
      _≤C*(B+1)^t := by
        apply count
        intro p hp
        obtain ⟨pin,ex⟩ := mem_filter.mp hp
        obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pin
        have mono : coefficientRoot t p≤B := Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) (by positivity))
        exact ⟨pr,monoE mono ex⟩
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


theorem sparse_exception_density (s t d T : ℕ) :
    Tendsto (fun X => primeFraction X (fun p => SparseException s t d T p
      (coefficientRoot (t*s+1) p))) atTop (𝓝 0) :=
  height_exception_density (t*s+1) _ (fun h => sparse_exception_mono h) (sparse_exception_prime_count s t d T)

#print axioms height_exception_density
#print axioms sparse_exception_density
end
end Erdos478.SparseCoordinates
