import Green51SparseCoverWaitingMeans

/-! # A finite binomial formula for the mean graph-cover waiting time -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51PowerOrbitOptima Green51SparseOrbitCounts
open Green51CubicStoppingTimes
open scoped Classical BigOperators Topology

namespace Green51SparseCoverTime

theorem binomial_failure (M : ℕ) (a : ℝ) :
    1-(1-a)^M=∑ k∈range M,(M.choose (k+1):ℝ)*(-1)^k*a^(k+1) := by
  have bin := add_pow (-a) (1:ℝ) M
  rw [sum_range_succ'] at bin
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at bin
  have base : -a+1=1-a := by ring
  rw [base] at bin
  calc
    _ = -(∑ k∈range M,(-a)^(k+1)*(M.choose (k+1):ℝ)) := by linarith only [bin]
    _ = _ := by
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro k hk
      rw [show -a=(-1)*a by ring,mul_pow,pow_succ (-1:ℝ)]
      ring

theorem rate_interchange (n k : ℕ) : (rate n)^k=(rate k)^n := by
  simp only [rate,one_div_pow,←pow_mul,Nat.mul_comm]

theorem model_mean_formula (M : ℕ) :
    independentMean M=∑ k∈range M,(M.choose (k+1):ℝ)*(-1)^k/(1-rate (k+1)) := by
  let c := fun k : ℕ => (M.choose (k+1):ℝ)*(-1)^k
  have geo (k : ℕ) : HasSum (fun n : ℕ => c k*(rate n)^(k+1)) (c k/(1-rate (k+1))) := by
    have lt : rate (k+1) < 1 := by
      unfold rate
      exact (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
    have s := (hasSum_geometric_of_lt_one (unit_rate (k+1)).1.le lt).mul_left (c k)
    simpa only [div_eq_mul_inv,rate_interchange (k+1)] using s
  have series (s : Finset ℕ) : HasSum (fun n : ℕ => ∑ k∈s,c k*(rate n)^(k+1))
      (∑ k∈s,c k/(1-rate (k+1))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => simpa only [sum_insert hk] using (geo k).add ih
  calc
    independentMean M = ∑' n : ℕ,∑ k∈range M,c k*(rate n)^(k+1) := by
      apply tsum_congr
      intro n
      exact binomial_failure M (rate n)
    _ = _ := (series (range M)).tsum_eq

universe u

theorem graph_mean_formula {K : ℕ → Type u} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]
    (m e : ℕ → ℕ) (z : ∀ i,ℕ → K i) (grow : Tendsto m atTop atTop)
    (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) :
    let M := fun i => population (K i) (m i) (e i)
    Tendsto (fun i => meanTime (z i) (e i)-
      ∑ k∈range (M i),(Nat.choose (M i) (k+1):ℝ)*(-1)^k/(1-rate (k+1))) atTop (𝓝 0) := by
  simpa only [←model_mean_formula] using (stopping_law m e z grow hm dim thin).2

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.binomial_failure
#print axioms Green51SparseCoverTime.rate_interchange
#print axioms Green51SparseCoverTime.model_mean_formula
#print axioms Green51SparseCoverTime.graph_mean_formula
