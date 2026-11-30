import Erdos478MultiplicativeExceptionalCount
import Erdos478SublinearCoefficientHeight
import Erdos478IntegralMeanCalibration
import Erdos478JointSpacingDensity

/-! Almost all ordinary primes exclude short power relations at the growing
height ceiling p^(1/(s+2)), simultaneously over bounded gap types. -/
namespace Erdos478.MultiplicativeErasures
open Finset Filter Real Topology DoublingErasures PrimeSpacing
open scoped Classical
noncomputable section

def wordRadius (s p : ℕ) := coefficientRoot (s+1) p

theorem radius_mono (s : ℕ) : Monotone (wordRadius s) := by
  intro p q h
  apply Nat.ceil_mono
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by positivity)

theorem short_relation_density_zero (s K : ℕ) :
    Tendsto (fun X => primeFraction X (fun p => ShortRelation s K p (wordRadius s p)))
      atTop (𝓝 0) := by
  obtain ⟨C,count⟩ := short_relation_count s K
  let c := log 2/2
  have cp : 0<c := by dsimp [c];positivity
  let A : ℝ := C*2^(s+1)
  have lim := (coefficient_volume_limit (s+1)).const_mul (A/c)
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold primeFraction;positivity) _ lim
  filter_upwards [MaximalWindows.chebyshev_denominator,eventually_ge_atTop 2,
    (coefficient_root_grows (s+1)).eventually_ge_atTop 1,Nat.tendsto_primeCounting.eventually_gt_atTop 0]
    with X den big radiuspos pc
  let B := wordRadius s X
  let P := (Nat.primesLE X).filter (fun p => ShortRelation s K p (wordRadius s p))
  have cnt : P.card≤C*(B+1)^(s+1) := by
    apply count
    intro p hp
    obtain ⟨pin,t,y,a,inT,large,sep,root,nz,small,eq⟩ := mem_filter.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pin
    exact ⟨pr,t,y,a,inT,large,sep,root,nz,fun i => (small i).trans (radius_mono s le),eq⟩
  have bpos : 1≤B := radiuspos
  have natural : P.card≤C*2^(s+1)*B^(s+1) := by
    apply cnt.trans
    rw [Nat.mul_assoc,←mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have realbound : (P.card:ℝ)≤A*(B:ℝ)^(s+1) := by dsimp [A];exact_mod_cast natural
  have x : 0<(X:ℝ) := by exact_mod_cast (by omega : 0<X)
  have pcpos : 0<(X.primeCounting:ℝ) := by exact_mod_cast pc
  have ll : 0≤log (X:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1≤X))
  change (P.card:ℝ)/X.primeCounting ≤ A/c*(((B:ℝ)^(s+1))*log X/X)
  rw [div_mul_div_comm,div_le_div_iff₀ pcpos (mul_pos cp x)]
  calc
    _≤P.card*(X.primeCounting*log (X:ℝ)) := mul_le_mul_of_nonneg_left den (Nat.cast_nonneg _)
    _≤(A*(B:ℝ)^(s+1))*(X.primeCounting*log (X:ℝ)) :=
      mul_le_mul_of_nonneg_right realbound (mul_nonneg pcpos.le ll)
    _=_ := by ring

#print axioms radius_mono
#print axioms short_relation_density_zero
end
end Erdos478.MultiplicativeErasures
