import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Finset

namespace Erdos478.FiberLogSurvival

def weight (N : ℕ) (x : ℝ) (h : ℕ) : ℝ := (N.choose h : ℝ) * x^h * (1-x)^(N-h)

theorem weight_nonneg (N h : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ weight N x h := by
  unfold weight
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)) (pow_nonneg (by linarith) _)

theorem weight_total (N : ℕ) (x : ℝ) : ∑ h ∈ range (N+1), weight N x h = 1 := by
  have eq := add_pow x (1-x) N
  rw [show x+(1-x)=1 by ring,one_pow] at eq
  rw [eq]
  apply sum_congr rfl
  intro h _
  unfold weight
  ring

theorem weight_shift (N h : ℕ) (x : ℝ) :
    (h+1 : ℝ) * weight (N+1) x (h+1) = (N+1 : ℝ)*x*weight N x h := by
  have eq : ((N+1).choose (h+1) : ℝ)*(h+1) = (N+1 : ℝ)*N.choose h := by
    exact_mod_cast (Nat.add_one_mul_choose_eq N h).symm
  simp only [weight,pow_succ,Nat.add_sub_add_right]
  linear_combination x^h*x*(1-x)^(N-h)*eq

theorem weighted_shift (N : ℕ) (x : ℝ) (F : ℕ → ℝ) :
    ∑ h ∈ range (N+2), (h : ℝ)*weight (N+1) x h * F h =
      (N+1 : ℝ)*x * ∑ h ∈ range (N+1), weight N x h * F (h+1) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_add_one,weight_shift]
  apply sum_congr rfl
  intro h _
  ring

theorem weight_mean (N : ℕ) (x : ℝ) :
    ∑ h ∈ range (N+1), (h : ℝ)*weight N x h = (N : ℝ)*x := by
  cases N with
  | zero => simp
  | succ k => simpa only [mul_one,weight_total,Nat.cast_add_one] using weighted_shift k x (fun _ => 1)

theorem weight_pairs (N : ℕ) (x : ℝ) :
    ∑ h ∈ range (N+1), (h : ℝ)*weight N x h*(h-1) = (N : ℝ)*(N-1)*x^2 := by
  cases N with
  | zero => simp
  | succ k =>
    have q := weighted_shift k x (fun h => (h : ℝ)-1)
    simp only [Nat.cast_add_one,add_sub_cancel_right] at q ⊢
    rw [q]
    simp_rw [mul_comm (weight k x _)];rw [weight_mean];ring

theorem weight_variance (N : ℕ) (x : ℝ) :
    ∑ h ∈ range (N+1), ((h : ℝ)-N*x)^2*weight N x h = (N : ℝ)*x*(1-x) := by
  calc
    _ = ∑ h ∈ range (N+1), ((h : ℝ)*weight N x h*(h-1) +
        (1-2*N*x)*((h : ℝ)*weight N x h) + ((N:ℝ)*x)^2*weight N x h) := by
      apply sum_congr rfl
      intro h _
      ring
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,weight_pairs,weight_mean,weight_total];ring

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.weight_total
#print axioms Erdos478.FiberLogSurvival.weight_variance
