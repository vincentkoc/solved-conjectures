import Erdos478SampleSizeFluctuations

open Finset

namespace Erdos478.FiberLogSurvival

noncomputable def average (N : ℕ) (x : ℝ) (s : ℕ → ℝ) := ∑ h ∈ range (N+1), s h * weight N x h

theorem quadratic_cost (N : ℕ) (x g C : ℝ) (s : ℕ → ℝ) :
    average N x (fun h => s h + ((h : ℝ)-N*x)^2/g^2 + C) =
      average N x s + (N : ℝ)*x*(1-x)/g^2 + C := by
  unfold average
  simp only [add_mul,sum_add_distrib,←mul_sum,weight_total,mul_one]
  congr 1
  congr 1
  rw [←weight_variance,Finset.sum_div]
  apply sum_congr rfl
  intro _ _
  ring

theorem average_mono (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) {s q : ℕ → ℝ}
    (h : ∀ j ≤ N, s j ≤ q j) : average N x s ≤ average N x q := by
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (h j (Nat.le_of_lt_succ (mem_range.mp hj))) (weight_nonneg N j hx h1)

theorem average_const (N : ℕ) (x C : ℝ) : average N x (fun _ => C) = C := by
  rw [average,←mul_sum,weight_total,mul_one]

theorem transfer_upper {N H : ℕ} (s : ℕ → ℝ) {x g : ℝ} (fits : H ≤ N) (hx : 0 ≤ x) (h1 : x ≤ 1)
    (pg : 0 < g) (sep : (N : ℝ)*x+g ≤ H) (bd : ∀ j ≤ N, 0 ≤ s j ∧ s j ≤ 1)
    (anti : ∀ i j, i ≤ j → j ≤ N → s j ≤ s i) :
    s H ≤ average N x s + (N : ℝ)*x*(1-x)/g^2 := by
  have le : ∀ j ≤ N, s H ≤ s j + ((j : ℝ)-N*x)^2/g^2 + 0 := by
    intro j hj
    by_cases h : j ≤ H
    · linarith [anti j H h fits, (show 0 ≤ ((j : ℝ)-N*x)^2/g^2 by positivity)]
    · have high : (H : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_ge h
      have bound : 1 ≤ ((j : ℝ)-N*x)^2/g^2 := (le_div_iff₀ (sq_pos_of_pos pg)).2 (by
        nlinarith [sq_nonneg ((j : ℝ)-N*x-g), mul_nonneg pg.le (show 0 ≤ (j : ℝ)-N*x-g by linarith)])
      linarith [(bd H fits).2,(bd j hj).1]
  have hh := average_mono N hx h1 le
  rw [quadratic_cost N x g 0 s,average_const,add_zero] at hh
  exact hh

theorem transfer_lower {N H : ℕ} (s : ℕ → ℝ) {x g : ℝ} (fits : H ≤ N) (hx : 0 ≤ x) (h1 : x ≤ 1)
    (pg : 0 < g) (sep : (H : ℝ)+g ≤ N*x) (bd : ∀ j ≤ N, 0 ≤ s j ∧ s j ≤ 1)
    (anti : ∀ i j, i ≤ j → j ≤ N → s j ≤ s i) :
    average N x s ≤ s H + (N : ℝ)*x*(1-x)/g^2 := by
  have le : ∀ j ≤ N, s j ≤ s H + ((j : ℝ)-N*x)^2/g^2 + 0 := by
    intro j hj
    by_cases h : H ≤ j
    · linarith [anti H j h hj, (show 0 ≤ ((j : ℝ)-N*x)^2/g^2 by positivity)]
    · have low : (j : ℝ) ≤ H := by exact_mod_cast Nat.le_of_not_ge h
      have bound : 1 ≤ ((j : ℝ)-N*x)^2/g^2 := (le_div_iff₀ (sq_pos_of_pos pg)).2 (by
        nlinarith [sq_nonneg ((N:ℝ)*x-j-g), mul_nonneg pg.le (show 0 ≤ (N:ℝ)*x-j-g by linarith)])
      linarith [(bd H fits).1,(bd j hj).2]
  have hh := average_mono N hx h1 le
  rw [quadratic_cost N x g 0 (fun _ => s H),average_const,add_zero] at hh
  exact hh

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.transfer_upper
#print axioms Erdos478.FiberLogSurvival.transfer_lower
