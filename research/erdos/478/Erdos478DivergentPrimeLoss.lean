import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! The loss contributed by one fresh coordinate is comparable to the
reciprocal of its prime. The resulting exponential upper bound vanishes. -/

namespace Erdos478.PrimeLengthSieve
open Finset Filter Topology
noncomputable section

def primeLoss (q : ℕ) : ℝ := if q.Prime ∧ 5≤q then 1/(4*(q:ℝ)) else 0

def lossBudget (n : ℕ) : ℝ := ∑ q∈range (n+1),primeLoss q

theorem prime_loss_nonneg (q : ℕ) : 0≤primeLoss q := by
  unfold primeLoss
  split_ifs <;> positivity

theorem loss_budget_succ (n : ℕ) : lossBudget (n+1)=lossBudget n+primeLoss (n+1) :=
  sum_range_succ _ _

theorem prime_loss_not_summable : ¬Summable primeLoss := by
  intro h
  apply not_summable_one_div_on_primes
  have eventual : (fun n : ℕ => 4*primeLoss n) =ᶠ[cofinite]
      Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 5] with n large
    by_cases pr : n.Prime
    · simp only [primeLoss,pr,large,and_self,if_true,Set.indicator_of_mem (show n∈{p : ℕ | p.Prime} from pr)]
      ring
    · simp [primeLoss,pr]
  exact (summable_congr_cofinite eventual).mp (h.mul_left 4)

theorem loss_budget_diverges : Tendsto lossBudget atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg prime_loss_nonneg).mp prime_loss_not_summable
  exact h.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)

theorem sieve_survival_limit : Tendsto (fun n => Real.exp (-lossBudget n)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp loss_budget_diverges)

#print axioms primeLoss
#print axioms lossBudget
#print axioms prime_loss_nonneg
#print axioms loss_budget_succ
#print axioms prime_loss_not_summable
#print axioms loss_budget_diverges
#print axioms sieve_survival_limit
end
end Erdos478.PrimeLengthSieve
