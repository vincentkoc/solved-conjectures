import Green51PartitionExponentialScales
import Green51SublinearBlockingBudget

/-! # The exponential label count exceeds the cost of excluding every flat -/

open scoped Pointwise

open Filter Real Green51PopularBlockers
open scoped Topology
namespace Green51PartitionFailure

theorem constant_rate (c : ℝ) :
    Tendsto (fun n : ℕ => log c/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _

theorem times_constant {f : ℕ → ℝ} {a : ℝ} (c : ℝ) (hc : 0 < c)
    (hp : ∀ᶠ n in atTop,0 < f n)
    (h : Tendsto (fun n : ℕ => log (f n)/n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => log (c*f n)/n) atTop (𝓝 a) := by
  simpa only [zero_add] using rate_product (f:=fun _ => c) (g:=f)
    (hp.mono (fun _ p => ⟨hc,p⟩)) (constant_rate c) h

theorem cube_rate :
    Tendsto (fun n : ℕ => log ((2:ℝ)^n)/n) atTop (𝓝 (log 2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [log_pow]
  have nr : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp

theorem capacity_conditions (L b : ℕ → ℕ) (β : ℝ) (bp : 0 < β) (bs : β < log 2)
    (lp : ∀ᶠ n in atTop,0 < L n)
    (rate : Tendsto (fun n : ℕ => log (L n:ℝ)/n) atTop (𝓝 β))
    (sub : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,b n < n ∧ 2*(cost n (b n)+1) ≤ L n ∧ 4*L n ≤ 2^n := by
  have cp : ∀ᶠ n : ℕ in atTop,0 < (cost n (b n):ℝ) :=
    Eventually.of_forall fun n => by exact_mod_cast cost_positive n (b n)
  have lpos : ∀ᶠ n : ℕ in atTop,0 < (L n:ℝ) := lp.mono fun n h => by exact_mod_cast h
  have four := times_constant 4 (by norm_num) cp (sublinear_cost b sub)
  have test := exponential_comparison bp
    (show ∀ᶠ n : ℕ in atTop,0 < 4*(cost n (b n):ℝ) ∧ 0 < (L n:ℝ) from
      by filter_upwards [cp,lpos] with n c l;exact ⟨by positivity,l⟩) four rate
  have big := exponential_comparison bs
    (show ∀ᶠ n : ℕ in atTop,0 < 4*(L n:ℝ) ∧ 0 < (2:ℝ)^n from
      by filter_upwards [lpos] with n l;constructor <;> positivity)
    (times_constant 4 (by norm_num) lpos rate) cube_rate
  filter_upwards [test,big,sub.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1]
    with n a c r hn
  have nr : 0 < (n:ℝ) := by exact_mod_cast hn
  have bn := (div_lt_iff₀ nr).mp r
  have capacity : 4*(cost n (b n)) ≤ L n := by exact_mod_cast a
  refine ⟨by exact_mod_cast (show (b n:ℝ)<n by linarith),?_,by exact_mod_cast c⟩
  have live := cost_positive n (b n)
  omega

end Green51PartitionFailure

#print axioms Green51PartitionFailure.constant_rate
#print axioms Green51PartitionFailure.times_constant
#print axioms Green51PartitionFailure.cube_rate
#print axioms Green51PartitionFailure.capacity_conditions
