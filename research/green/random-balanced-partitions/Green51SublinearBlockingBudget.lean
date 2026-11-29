import Green51SquarefreeReadings

/-! # Subexponential cost of testing all subspaces of sublinear codimension -/

open scoped Pointwise

open Finset Filter Real Green51PopularBlockers
open scoped Topology
namespace Green51PartitionFailure

theorem cost_positive (n b : ℕ) : 0 < cost n b := by
  unfold cost
  have h := single_le_sum (f:=fun j => n.choose j) (fun i _ => Nat.zero_le _)
    (mem_range.mpr (show 0 < b+1 by omega))
  exact lt_of_lt_of_le Nat.zero_lt_one (by simpa using h)

theorem cost_generating {n b : ℕ} (bn : b≤n) {x : ℝ} (pos : 0 < x) (small : x≤1) :
    (cost n b:ℝ)*x^b ≤ (1+x)^n := by
  have pos' (i : ℕ) : 0≤(n.choose i:ℝ)*x^i := by positivity
  calc (cost n b:ℝ)*x^b = ∑ i∈range (b+1),(n.choose i:ℝ)*x^b := by
         simp [cost,Nat.cast_sum,sum_mul]
       _ ≤ ∑ i∈range (b+1),(n.choose i:ℝ)*x^i := by
         apply sum_le_sum
         intro i hi
         exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le small
           (show i≤b by simpa using mem_range.mp hi)) (by positivity)
       _ ≤ ∑ i∈range (n+1),(n.choose i:ℝ)*x^i :=
         sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.succ_le_succ bn)) (fun i _ _ => pos' i)
       _ = _ := by simpa [mul_comm,add_comm] using (add_pow x 1 n).symm

theorem sublinear_cost (b : ℕ → ℕ) (sub : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => log (cost n (b n):ℝ)/n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let x := min 1 (ε/4)
  have xp : 0 < x := lt_min (by norm_num) (by positivity)
  have x1 : x≤1 := min_le_left _ _
  have xe : x≤ε/4 := min_le_right _ _
  have rest := sub.mul_const (-(log x))
  have negligible : ∀ᶠ n : ℕ in atTop,((b n:ℝ)/n)*(-(log x)) < ε/2 :=
    (show Tendsto (fun n : ℕ => ((b n:ℝ)/n)*(-(log x))) atTop (𝓝 0) from
      by simpa only [zero_mul] using rest).eventually_lt_const (by linarith)
  filter_upwards [negligible,sub.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1]
    with n tiny ratio hn
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have bn : b n≤n := by
    have h := (div_lt_iff₀ nr).mp ratio
    exact_mod_cast (show (b n:ℝ)≤n by linarith)
  have cp : (1:ℝ)≤cost n (b n) := by exact_mod_cast cost_positive n (b n)
  have bound := log_le_log (show 0 < (cost n (b n):ℝ)*x^(b n) by positivity)
    (cost_generating bn xp x1)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at bound
  have lin : log (1+x)≤x := by linarith only [log_le_sub_one_of_pos (show 0<(1+x) by positivity)]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (log_nonneg cp) nr.le)]
  apply (div_lt_iff₀ nr).mpr
  rw [div_mul_eq_mul_div,(div_lt_iff₀ nr)] at tiny
  nlinarith only [bound,tiny,mul_le_mul_of_nonneg_left (lin.trans xe) nr.le,mul_pos he nr]

end Green51PartitionFailure

#print axioms Green51PartitionFailure.cost_positive
#print axioms Green51PartitionFailure.cost_generating
#print axioms Green51PartitionFailure.sublinear_cost
