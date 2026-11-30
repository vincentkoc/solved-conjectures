import Erdos478FactorialSieveModuli
import Erdos478PrimeSieveSoundness
import Erdos478PrimeSieveFractions

/-! At the factorial-square modulus one obtains sound reduced classes
whose exceptional fraction tends to zero. -/

namespace Erdos478.PrimeLengthSieve
open Finset Filter Topology
noncomputable section

theorem factorial_sieve_stage (n : ℕ) :
    ∃ s : Finset (ZMod (factorialMod n))ˣ, survivorsSound s ∧
      survivorFraction s≤Real.exp (-lossBudget n) := by
  classical
  induction n with
  | zero =>
    refine ⟨univ,univ_survivors_sound _,?_⟩
    have total : (univ : Finset (ZMod (factorialMod 0))ˣ).card=(factorialMod 0).totient :=
      card_univ.trans (ZMod.card_units_eq_totient _)
    simp only [survivorFraction,total]
    norm_num [factorialMod,lossBudget,primeLoss]
  | succ n ih =>
    obtain ⟨s,sound,prior⟩ := ih
    rw [factorial_mod_succ]
    by_cases good : (n+1).Prime ∧ 5≤n+1
    · let : Fact (n+1).Prime := ⟨good.1⟩
      let cop := factorial_prime_coordinate good.1
      have period := factorial_contains_period good.2
      refine ⟨primeRefinement cop s,prime_survivors_sound good.2 cop (factorial_contains_four good.2) period sound,?_⟩
      rw [loss_budget_succ]
      exact exponential_contraction (survivor_fraction_nonneg s) prior
        (refined_fraction_bound good.2 cop period s)
    · let div : factorialMod n∣factorialMod n*(n+1)^2 := dvd_mul_right _ _
      refine ⟨liftedClasses div s,lifted_survivors_sound div sound,?_⟩
      rw [lifted_fraction_exact,loss_budget_succ,primeLoss,if_neg good,add_zero]
      exact prior

theorem small_sieve_stage {ε : ℝ} (pos : 0<ε) :
    ∃ n : ℕ, ∃ s : Finset (ZMod (factorialMod n))ˣ, survivorsSound s ∧ survivorFraction s<ε := by
  obtain ⟨n,hn⟩ := (sieve_survival_limit.eventually_lt_const pos).exists
  obtain ⟨s,sound,bound⟩ := factorial_sieve_stage n
  exact ⟨n,s,sound,bound.trans_lt hn⟩

#print axioms factorial_sieve_stage
#print axioms small_sieve_stage
end
end Erdos478.PrimeLengthSieve
