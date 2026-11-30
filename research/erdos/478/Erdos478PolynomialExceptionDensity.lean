import Erdos478PolynomialExceptionPrimeCount
import Erdos478SublinearCoefficientHeight
import Erdos478IntegralMeanCalibration
import Erdos478JointSpacingDensity

/-! Both coefficient scales fit one power of the prime-counting cutoff. -/
namespace Erdos478.PolynomialErasures
open Finset Filter Real Topology DoublingErasures PrimeSpacing
open scoped Classical
noncomputable section

theorem scaled_exception_count (s T d u t : ℕ) (budget : u*(d+1)+(s+1)+1≤t) :
    ∃ A : ℕ,∀ B (P : Finset ℕ),0<B →
      (∀ p∈P,p.Prime ∧ CoordinateException s T d p (B^u) B) → P.card≤A*B^t := by
  obtain ⟨C,ht⟩ := coordinate_exception_prime_count s T d
  let A := C*2^(d+1)*2^(s+1)*(u+2)
  refine ⟨A,?_⟩
  intro B P pos all
  have powpos : 0<B^u := Nat.pow_pos pos
  have height : B^u≤2^(B*u) := by rw [pow_mul];exact Nat.pow_le_pow_left B.lt_two_pow_self.le _
  have logcap := Nat.log_mono_right (b:=2) height
  rw [Nat.log_pow (by decide : 1<2)] at logcap
  have lc : Nat.log 2 (B^u)+2≤(u+2)*B := by nlinarith
  calc
    _≤C*(B^u+1)^(d+1)*(B+1)^(s+1)*(Nat.log 2 (B^u)+2) := ht _ _ P all
    _≤C*(2*B^u)^(d+1)*(2*B)^(s+1)*((u+2)*B) := by gcongr <;> omega
    _=A*B^(u*(d+1)+(s+1)+1) := by
      simp only [A,mul_pow,pow_mul,pow_add,pow_one];ring
    _≤A*B^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos budget)

theorem polynomial_exception_density_zero (s T d u t : ℕ) (budget : u*(d+1)+(s+1)+1≤t) :
    Tendsto (fun X => primeFraction X (fun p =>
      CoordinateException s T d p ((coefficientRoot t p)^u) (coefficientRoot t p))) atTop (𝓝 0) := by
  obtain ⟨A,count⟩ := scaled_exception_count s T d u t budget
  let c := log 2/2
  have cp : 0<c := by dsimp [c];positivity
  have lim := (coefficient_volume_limit t).const_mul ((A:ℝ)/c)
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => by unfold primeFraction;positivity) _ lim
  filter_upwards [MaximalWindows.chebyshev_denominator,eventually_ge_atTop 2,
    (coefficient_root_grows t).eventually_ge_atTop 1,Nat.tendsto_primeCounting.eventually_gt_atTop 0]
    with X den big radiuspos pc
  let B := coefficientRoot t X
  let P := (Nat.primesLE X).filter (fun p => CoordinateException s T d p ((coefficientRoot t p)^u) (coefficientRoot t p))
  have cnt : P.card≤A*B^t := by
    apply count B P radiuspos
    intro p hp
    obtain ⟨pin,ex⟩ := mem_filter.mp hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp pin
    have mono : coefficientRoot t p≤B := Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) (by positivity))
    exact ⟨pr,coordinate_exception_mono (Nat.pow_le_pow_left mono _) mono ex⟩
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

#print axioms scaled_exception_count
#print axioms polynomial_exception_density_zero
end
end Erdos478.PolynomialErasures
