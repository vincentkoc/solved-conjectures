import Erdos478JointSpacingHarmonic
import Erdos478PrimeSpacingDensity

/-! # A single bad-prime bound across unequal gap lengths and all separations -/
namespace Erdos478.PrimeSpacing
open Finset Real
open scoped Classical
noncomputable section

def logCut (c : ℝ) (p : ℕ) := ⌊(p:ℝ)/(log p)^c⌋₊

def jointExceptional (c : ℝ) (X : ℕ) :=
  (Nat.primesLE X).filter fun p => lightPair p (logCut c p)

private theorem budget_le {M X : ℕ} (hx : 4≤X) (hL : 1≤log X) (hm : M≤X) :
    jointBudget M≤8*(M:ℝ)*(log X)^3 := by
  rcases Nat.eq_zero_or_pos M with rfl|pos
  · simp [jointBudget]
  have x : (4:ℝ)≤X := by exact_mod_cast hx
  have mx : (M:ℝ)≤X := by exact_mod_cast hm
  have l := Real.log_le_log (Nat.cast_pos.mpr pos) mx
  have a : 2*(M:ℝ)+2≤(X:ℝ)^2 := by nlinarith [sq_nonneg ((X:ℝ)-2)]
  have loga := Real.log_le_log (by positivity : 0<2*(M:ℝ)+2) a
  rw [Real.log_pow] at loga
  have base : 0≤1+log M := by linarith [Real.log_nonneg (show (1:ℝ)≤M by exact_mod_cast pos)]
  have sq := pow_le_pow_left₀ base (by linarith : 1+log M≤2*log X) 2
  have both := mul_le_mul (mul_le_mul_of_nonneg_left loga (Nat.cast_nonneg M)) sq
    (sq_nonneg (1+log M)) (by positivity)
  unfold jointBudget
  convert! both using 1;push_cast;ring

/-- Bound all primes in the top square-root interval by the same positive integer.
No monotonicity of p/(log p)^c at small primes is required. -/
theorem joint_count_bound {c : ℝ} (hc : 0≤c) {X : ℕ} (hx : 4≤X) (large : 2≤log X) :
    ((jointExceptional c X).card:ℝ)*log X ≤ (sqrt X+1)*log X+
      2*(8*(X:ℝ)*(log X)^3/(log X/2)^c) := by
  let E := jointExceptional c X
  let U := E.filter fun p : ℕ => sqrt (X:ℝ)≤p
  let Y := (X:ℝ)/(log X/2)^c
  let M := ⌊Y⌋₊
  have x : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have den : 1≤(log X/2)^c := Real.one_le_rpow (by linarith) hc
  have pp : 0<(log X/2)^c := by linarith
  have cap : (M:ℝ)≤Y := Nat.floor_le (div_nonneg x.le pp.le)
  have le : M≤X := by
    have z : Y≤X := div_le_self x.le den
    exact_mod_cast cap.trans z
  have primeData (p : ℕ) (hu : p∈U) : p.Prime ∧ p∣jointCertificate M := by
    obtain ⟨he,high⟩ := mem_filter.mp hu
    obtain ⟨hpr,hpair⟩ := mem_filter.mp he
    obtain ⟨pX,pr⟩ := Nat.mem_primesLE.mp hpr
    have logs := Real.log_le_log (Real.sqrt_pos.mpr x) high
    rw [Real.log_sqrt x.le] at logs
    have den' : (log X/2)^c≤(log p)^c := Real.rpow_le_rpow (by linarith) logs hc
    have cap' : logCut c p≤M := Nat.floor_mono (div_le_div₀ x.le (Nat.cast_le.mpr pX) pp den')
    exact ⟨pr,lightPair_dvd pr (lightPair_mono cap' hpair)⟩
  have upper := (divisor_weights U (jointCertificate_pos M) primeData).trans (joint_log M)
  have lb := sum_le_sum (fun p (hu : p∈U) =>
    Real.log_le_log (Real.sqrt_pos.mpr x) (mem_filter.mp hu).2)
  rw [sum_const,nsmul_eq_mul] at lb
  apply count_from_high (by omega) E
  apply (lb.trans upper).trans
  apply (budget_le hx (by linarith) le).trans
  calc
    _≤8*Y*(log X)^3 := by gcongr
    _=_ := by dsimp [Y];ring

#print axioms logCut
#print axioms jointExceptional
#print axioms joint_count_bound
end
end Erdos478.PrimeSpacing
