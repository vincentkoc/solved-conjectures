import FormalConjectures.Wikipedia.RefactorableNumber
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic

/-! A square divisible by its divisor count has a restricted number of prime factors of exponent one in its root. -/
namespace RefactorableNumber.SquareRootCount
open Finset

def simpleFactors (a : ℕ) := a.primeFactors.filter fun p => a.factorization p=1

theorem original_type : (type_of% @RefactorableNumber.infinitely_many_consecutive_refactorable_pairs) ↔
    {n : ℕ | n.IsRefactorable ∧ (n+1).IsRefactorable}.Infinite := Iff.rfl

theorem three_power_divides {a : ℕ} (pos : 0<a) :
    3^(simpleFactors a).card ∣ (a^2).divisors.card := by
  have sub : simpleFactors a ⊆ (a^2).primeFactors := by
    simpa only [simpleFactors,Nat.primeFactors_pow a (by decide : (2:ℕ)≠0)] using
      (filter_subset (fun p => a.factorization p=1) a.primeFactors)
  have div := prod_dvd_prod_of_subset (simpleFactors a) (a^2).primeFactors
    (fun p => (a^2).factorization p+1) sub
  have eq : ∏ p∈simpleFactors a, ((a^2).factorization p+1) =
      ∏ _p∈simpleFactors a, (3:ℕ) := by
    apply prod_congr rfl
    intro p hp
    have one := (mem_filter.mp hp).2
    simp [Nat.factorization_pow,Finsupp.smul_apply,one]
  rw [eq,prod_const] at div
  rwa [Nat.card_divisors (by positivity)]

theorem simple_factor_budget {a : ℕ} (root : (a^2).IsRefactorable) :
    (simpleFactors a).card ≤ 2*a.factorization 3 := by
  have pos : 0<a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at root
  have div := dvd_trans (three_power_divides pos) root.2
  have val := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : a^2≠0)).mp div
  simpa [Nat.factorization_pow,Finsupp.smul_apply] using val

#print axioms RefactorableNumber.SquareRootCount.original_type
#print axioms RefactorableNumber.SquareRootCount.three_power_divides
#print axioms RefactorableNumber.SquareRootCount.simple_factor_budget

end RefactorableNumber.SquareRootCount
