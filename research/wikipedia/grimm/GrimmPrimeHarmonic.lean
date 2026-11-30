import GrimmSmoothRankin
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries

/-! An explicit prime harmonic upper estimate from the convergent Euler product. -/
namespace Grimm.SmoothIntervals
open Finset Set Real MeasureTheory

theorem zeta_upper {t : ℝ} (ht : 0<t) :
    (∑' n : ℕ, (n:ℝ)^(-(1+t))) ≤ 1+1/t := by
  let f (x : ℝ) := x^(-(1+t))
  have he : -(1+t) < -1 := by linarith
  have ha : AntitoneOn f (Ici (1:ℝ)) := fun x hx y _ h =>
    rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) h (by linarith)
  have h := AntitoneOn.tsum_comp_add_le_integral (f:=f) 1 (by simpa using ha) (integrableOn_Ioi_rpow_of_lt he (by norm_num))
    (fun x hx => rpow_nonneg (by
      have hh : (1:ℝ)<x := by simpa using hx
      linarith) _)
  simp only [Nat.cast_one,f] at h
  rw [integral_Ioi_rpow_of_lt he zero_lt_one] at h
  have summ := Real.summable_nat_rpow.mpr he
  rw [←summ.sum_add_tsum_nat_add 2]
  have hf : ∑ n ∈ range 2, (n:ℝ)^(-(1+t)) = 1 := by
    simp [sum_range_succ]
    exact Real.zero_rpow (by linarith)
  rw [hf]
  rw [add_le_add_iff_left]
  simpa only [show -(1+t)+1 = -t by ring, Real.one_rpow, neg_div_neg_eq] using h

theorem prime_reciprocal_bound {k : ℕ} (hk : 2 ≤ k) :
    (∑ p ∈ k.primesBelow,(p:ℝ)⁻¹) ≤ exp 1 * log (1+log k) := by
  let L := log (k:ℝ)
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<k by omega))
  let t := 1/L
  have tp : 0<t := by dsimp [t]; positivity
  let w := powerWeight (1+t)
  have small {p : ℕ} (hp : p.Prime) : ‖w p‖ < 1 := by
    change ‖(p:ℝ)^(-(1+t))‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith))
  have z := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f:=w) small k).2
  have summ : Summable (fun n : ℕ => w n) := Real.summable_nat_rpow.mpr (by linarith)
  have prodle := z.tsum_eq ▸ summ.tsum_subtype_le (fun n : ℕ => w n) k.smoothNumbers
    (fun n => show 0 ≤ (n:ℝ)^(-(1+t)) by positivity)
  have fac (p : ℕ) (h : p ∈ k.primesBelow) : 0 < 1 - w p := by
    have hh := lt_of_le_of_lt (le_abs_self (w p)) (small (Nat.prime_of_mem_primesBelow h))
    linarith
  have bound : ∏ p ∈ k.primesBelow,(1-w p)⁻¹ ≤ 1+L := by
    have b := prodle.trans (zeta_upper tp)
    simpa [t] using b
  have logs := Real.log_le_log (Finset.prod_pos (fun p hp => inv_pos.mpr (fac p hp))) bound
  rw [Real.log_prod (fun p hp => (inv_pos.mpr (fac p hp)).ne')] at logs
  have each (p : ℕ) (hp : p ∈ k.primesBelow) : (p:ℝ)⁻¹ ≤ exp 1 * log (1-w p)⁻¹ := by
    have ⟨pk,prime⟩ := Nat.mem_primesBelow.mp hp
    have pp : 0 < (p:ℝ) := by exact_mod_cast prime.pos
    have htL : log (p:ℝ)*t ≤ 1 := by
      dsimp [t]
      rw [mul_one_div,div_le_one lp]
      exact Real.log_le_log pp (by exact_mod_cast pk.le)
    have pow : (p:ℝ)^t ≤ exp 1 := by rw [rpow_def_of_pos pp]; exact exp_le_exp.mpr htL
    have id : (p:ℝ)⁻¹ = (p:ℝ)^t*w p := by
      change _ = (p:ℝ)^t * (p:ℝ)^(-(1+t))
      rw [←Real.rpow_add pp,show t + -(1+t) = -1 by ring,Real.rpow_neg_one]
    have lower := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr (fac p hp))
    rw [inv_inv] at lower
    have nn : 0 ≤ w p := by change 0 ≤ (p:ℝ)^(-(1+t)); positivity
    rw [id]
    exact (mul_le_mul_of_nonneg_right pow nn).trans (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le)
  have all := sum_le_sum (s:=k.primesBelow) each
  rw [←mul_sum] at all
  exact all.trans (mul_le_mul_of_nonneg_left logs (exp_pos _).le)

#print axioms Grimm.SmoothIntervals.zeta_upper
#print axioms Grimm.SmoothIntervals.prime_reciprocal_bound
end Grimm.SmoothIntervals
