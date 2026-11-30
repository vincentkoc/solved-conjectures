import GrimmPrimeHarmonic

/-! Cost of tilting the finite smooth Euler product towards small integers. -/
namespace Grimm.SmoothIntervals
open Finset Real

theorem tilted_product {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    ∏ p ∈ k.primesBelow,(1-(p:ℝ)^(-(1-d)))⁻¹ ≤
      exp (4*exp (1+d*log k)*log (1+log k)) := by
  let w (p : ℕ) := (p:ℝ)^(-(1-d))
  have hp {p : ℕ} (prime : p.Prime) : w p ≤ 3/4 := by
    have pos : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have big : (2:ℝ) ≤ p := by exact_mod_cast prime.two_le
    have sq : w p ^ 2 ≤ (p:ℝ)⁻¹ := by
      rw [show w p ^ 2 = (p:ℝ)^(-(1-d)*2) by
        change ((p:ℝ)^(-(1-d)))^2 = _
        simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast pos.le (-(1-d)) 2).symm]
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have upper : (p:ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) big
    norm_num at upper
    nlinarith
  have fp (p : ℕ) (h : p ∈ k.primesBelow) : 0<1-w p := by
    linarith [hp (Nat.prime_of_mem_primesBelow h)]
  have comp (p : ℕ) (h : p ∈ k.primesBelow) :
      log (1-w p)⁻¹ ≤ (4*exp (d*log k))*(p:ℝ)⁻¹ := by
    have ⟨pk,prime⟩ := Nat.mem_primesBelow.mp h
    have pos : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have nn : 0 ≤ w p := rpow_nonneg pos.le _
    have a := log_le_sub_one_of_pos (inv_pos.mpr (fp p h))
    have b : (1-w p)⁻¹-1 ≤ 4*w p := by
      rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ (fp p h)]
      nlinarith [mul_nonneg nn (show 0 ≤ 3-4*w p by linarith [hp prime])]
    have c : w p ≤ exp (d*log k)*(p:ℝ)⁻¹ := by
      have po : (p:ℝ)^d ≤ exp (d*log k) := by
        rw [rpow_def_of_pos pos]
        apply exp_le_exp.mpr
        simpa only [mul_comm d] using mul_le_mul_of_nonneg_right (Real.log_le_log pos (by exact_mod_cast pk.le)) hd
      rw [show w p = (p:ℝ)^d*(p:ℝ)⁻¹ by
        rw [←Real.rpow_neg_one,←Real.rpow_add pos]; unfold w; ring_nf]
      exact mul_le_mul_of_nonneg_right po (inv_nonneg.mpr pos.le)
    nlinarith only [a,b,c]
  have all := sum_le_sum (s:=k.primesBelow) comp
  rw [←Real.log_prod (fun p hp => (inv_pos.mpr (fp p hp)).ne'),←mul_sum] at all
  have big := all.trans (mul_le_mul_of_nonneg_left (prime_reciprocal_bound hk)
    (show 0 ≤ 4*exp (d*log k) by positivity))
  rw [Real.exp_add]
  change ∏ p ∈ k.primesBelow, (1-w p)⁻¹ ≤ _
  apply (Real.log_le_iff_le_exp (Finset.prod_pos (fun p hp => inv_pos.mpr (fp p hp)))).mp
  linarith only [big]

#print axioms Grimm.SmoothIntervals.tilted_product
end Grimm.SmoothIntervals
