import FormalConjectures.ErdosProblems.«66»
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! The generating series of the ordered representation count is the
square of the series for the basis, on the entire open unit disc. -/

open AdditiveCombinatorics Finset Filter
open scoped Topology

namespace Erdos66AbelSquareIdentity

open scoped Classical in
noncomputable def term (A : Set ℕ) (z : ℂ) (n : ℕ) := if n∈A then z^n else 0

noncomputable def series (A : Set ℕ) (z : ℂ) := ∑' n,term A z n

theorem norm_summable (A : Set ℕ) {z : ℂ} (h : ‖z‖<1) :
    Summable (fun n => ‖term A z n‖) := by
  apply (summable_geometric_of_lt_one (norm_nonneg z) h).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  classical
  by_cases a : n∈A <;> simp [term,a,norm_pow,pow_nonneg]

theorem coefficient (A : Set ℕ) (z : ℂ) (n : ℕ) :
    (∑ p∈antidiagonal n,term A z p.1 * term A z p.2)=(sumRep A n:ℂ)*z^n := by
  classical
  rw [sumRep_def]
  calc
    _ = ∑ p∈antidiagonal n,if p.1∈A ∧ p.2∈A then z^n else 0 := by
      apply sum_congr rfl
      intro p hp
      have e := mem_antidiagonal.mp hp
      by_cases h : p.1∈A <;> by_cases k : p.2∈A <;> simp [term,h,k,←pow_add,e]
    _ = _ := by rw [←sum_filter];simp

theorem square (A : Set ℕ) {z : ℂ} (h : ‖z‖<1) :
    series A z ^ 2=∑' n,(sumRep A n:ℂ)*z^n := by
  rw [sq,series,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (norm_summable A h) (norm_summable A h)]
  exact tsum_congr (coefficient A z)

theorem rep_summable (A : Set ℕ) {z : ℂ} (h : ‖z‖<1) :
    Summable (fun n => (sumRep A n:ℂ)*z^n) := by
  simpa only [←coefficient A z] using
    summable_sum_mul_antidiagonal_of_summable_norm' (norm_summable A h) (norm_summable A h).of_norm
      (norm_summable A h) (norm_summable A h).of_norm

end Erdos66AbelSquareIdentity
