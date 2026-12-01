import Erdos478MonotoneSampleTransfer

/-! A first-moment comparison has a multiplicative cost. Exponentially
small failure probabilities therefore survive passage to a fixed-size layer. -/
open Finset
namespace Erdos478.SampledRepeats
open FiberLogSurvival

theorem transfer_small_tail {N h : ℕ} (P : ℕ → ℝ) (ph : 0<h) (fits : h≤N)
    {x : ℝ} (hx : 0≤x) (x1 : x≤1) (pos : ∀ j≤N,0≤P j)
    (down : ∀ j≤h,P h≤P j) :
    (1-N*x/h)*P h≤average N x P := by
  have hreal : (0:ℝ)<h := by exact_mod_cast ph
  have inc (j : ℕ) (hj : j≤N) : P h - (j:ℝ)*(P h/h)≤P j := by
    by_cases le : j≤h
    · exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pos _ fits) hreal.le))).trans (down _ le)
    · have large : (h:ℝ)≤j := by exact_mod_cast (le_of_lt (Nat.lt_of_not_ge le))
      have m := mul_le_mul_of_nonneg_right large (div_nonneg (pos _ fits) hreal.le)
      have cancel : (h:ℝ)*(P h/h)=P h := by field_simp
      linarith [pos _ hj]
  have total := average_mono N hx x1 inc
  have eq : average N x (fun j : ℕ ↦ P h-(j:ℝ)*(P h/h))=(1-N*x/h)*P h := by
    unfold average
    simp only [sub_mul,sum_sub_distrib,←mul_sum,weight_total,mul_one]
    have moment : (∑ j∈range (N+1), (j:ℝ)*(P h/h)*weight N x j)=(N:ℝ)*x*(P h/h) := by
      rw [←weight_mean N x, sum_mul]
      exact sum_congr rfl (fun _ _ ↦ by ring)
    rw [moment]
    ring
  rwa [eq] at total

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.transfer_small_tail
