import Erdos478StartCertificateBudget
import Erdos478JointSpacingDensity

/-! # Counting primes with a short rational lift -/
namespace Erdos478.RationalStarts
open Finset Real PrimeSpacing
open scoped Classical
noncomputable section

theorem small_mono {p R S : ℕ} (rs : R≤S) : SmallLift p R → SmallLift p S := by
  rintro ⟨i,k,h,hk,a,b,hb,lift,cost⟩
  exact ⟨i,k,h,hk,a,b,hb,lift,cost.trans rs⟩

def costConstant : ℝ := 768/(log 2)^2

theorem cost_pos : 0<costConstant := by unfold costConstant;positivity

def badPrimes (cut : ℕ → ℕ) (X : ℕ) :=
  (Nat.primesLE X).filter fun p => SmallLift p (cut p)

theorem weight_bound (Q : Finset ℕ) {M X : ℕ} (mx : M≤X) (hx : 2≤X)
    (bad : ∀ p∈Q, p.Prime ∧ SmallLift p M) :
    ∑ p∈Q, log p≤costConstant*M*(log X)^3 := by
  apply (divisor_weights Q (hyper_pos M) (fun p h => ⟨(bad p h).1,small_dvd (bad p h).1 (bad p h).2⟩)).trans
  exact hyper_log mx hx

theorem bad_count {c : ℝ} (hc : 0≤c) {X : ℕ} (hx : 4≤X) (large : 2≤log X) :
    ((badPrimes (logCut c) X).card:ℝ)*log X≤(sqrt X+1)*log X+
      2*(costConstant*(X:ℝ)*(log X)^3/(log X/2)^c) := by
  let E := badPrimes (logCut c) X
  let U := E.filter fun p : ℕ => sqrt (X:ℝ)≤p
  let Y := (X:ℝ)/(log X/2)^c
  let M := ⌊Y⌋₊
  have x : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have den : 1≤(log X/2)^c := Real.one_le_rpow (by linarith) hc
  have pp : 0<(log X/2)^c := by linarith
  have cap : (M:ℝ)≤Y := Nat.floor_le (div_nonneg x.le pp.le)
  have mx : M≤X := by exact_mod_cast cap.trans (div_le_self x.le den)
  have bad (p : ℕ) (hu : p∈U) : p.Prime ∧ SmallLift p M := by
    obtain ⟨he,high⟩ := mem_filter.mp hu
    obtain ⟨hpr,hpair⟩ := mem_filter.mp he
    obtain ⟨pX,pr⟩ := Nat.mem_primesLE.mp hpr
    have logs := Real.log_le_log (Real.sqrt_pos.mpr x) high
    rw [log_sqrt x.le] at logs
    have den' : (log X/2)^c≤(log p)^c := Real.rpow_le_rpow (by linarith) logs hc
    have lim : logCut c p≤M := Nat.floor_mono (div_le_div₀ x.le (Nat.cast_le.mpr pX) pp den')
    exact ⟨pr,small_mono lim hpair⟩
  have lb := sum_le_sum (fun p (hu : p∈U) => Real.log_le_log (sqrt_pos.mpr x) (mem_filter.mp hu).2)
  rw [sum_const,nsmul_eq_mul] at lb
  apply count_from_high (by omega) E
  apply (lb.trans (weight_bound U mx (by omega) bad)).trans
  calc
    _≤costConstant*Y*(log X)^3 := by gcongr;exact cost_pos.le
    _=_ := by dsimp [Y];ring

#print axioms small_mono
#print axioms costConstant
#print axioms cost_pos
#print axioms badPrimes
#print axioms weight_bound
#print axioms bad_count
end
end Erdos478.RationalStarts
