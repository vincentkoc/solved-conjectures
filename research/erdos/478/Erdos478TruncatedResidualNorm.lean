import Erdos478BinomialResidualRecurrence

/-! A truncated squared norm estimates the smoothed bias for each fiber,
including fibers much larger than the smoothing degree. -/
namespace Erdos478.BinomialReadout
open Finset

theorem residual_energy {a : ℝ} (lo : 0≤a) (hi : a≤1) (k N : ℕ) :
    (∑ i∈range N,(residual a k i)^2)≤(a^k)^2*N := by
  induction k with
  | zero =>
    have bound (i : ℕ) : (residual a 0 i)^2≤1 := by
      simp only [residual,trials,signedChoose,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
      exact pow_le_one₀ (pow_nonneg lo _) (pow_le_one₀ lo hi)
    simpa using (sum_le_sum fun i (_ : i∈range N) ↦ bound i)
  | succ k ih =>
    simp only [residual_step,mul_pow,←mul_sum]
    have h := (prefix_contraction lo hi (residual a k) N).trans ih
    calc
      _ ≤ a^2*((a^k)^2*N) := mul_le_mul_of_nonneg_left h (sq_nonneg a)
      _ = _ := by rw [pow_succ];ring

theorem residual_point {a : ℝ} (lo : 0≤a) (hi : a≤1) (k n : ℕ) :
    |residual a k n|≤a^k*Real.sqrt (n+1) := by
  have elem : (residual a k n)^2≤∑ i∈range (n+1),(residual a k i)^2 :=
    single_le_sum (fun i _ ↦ sq_nonneg (residual a k i)) (self_mem_range_succ n)
  have energy := elem.trans (residual_energy lo hi k (n+1))
  have id : (a^k*Real.sqrt (n+1))^2=(a^k)^2*((n:ℝ)+1) := by rw [mul_pow,Real.sq_sqrt (by positivity)]
  have nn : 0≤a^k*Real.sqrt (n+1) := by positivity
  push_cast at energy
  exact le_of_sq_le_sq (by rw [sq_abs,id];exact energy) nn

theorem residual_linear {a : ℝ} (lo : 0≤a) (hi : a≤1) (k n : ℕ) :
    |residual a k n|≤a^k*(n+1) := by
  apply (residual_point lo hi k n).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg lo _)
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg (n:ℝ)]⟩

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.residual_energy
#print axioms Erdos478.BinomialReadout.residual_point
#print axioms Erdos478.BinomialReadout.residual_linear
