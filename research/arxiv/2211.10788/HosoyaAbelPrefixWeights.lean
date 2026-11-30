import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Removing a decreasing weight from a signed sequence using all of its partial sums. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Finset Real
noncomputable section

theorem abel_prefix_bound (f g : ℕ → ℝ) (x : ℕ) (nonneg : ∀ n, 0 ≤ f n)
    (dec : Antitone f) {E : ℝ}
    (partials : ∀ y ≤ x, |∑ i ∈ range (y+1), g i| ≤ E) :
    |∑ i ∈ range (x+1), f i * g i| ≤ f 0 * E := by
  let G := fun y : ℕ => ∑ i ∈ range (y+1), g i
  have eq := sum_range_by_parts f g (x+1)
  simp only [Nat.add_sub_cancel,smul_eq_mul] at eq
  rw [eq]
  have top : |f x * G x| ≤ f x * E := by
    rw [abs_mul,abs_of_nonneg (nonneg x)]
    exact mul_le_mul_of_nonneg_left (partials x le_rfl) (nonneg x)
  have tail := (abs_sum_le_sum_abs (fun i : ℕ => (f (i+1)-f i)*G i) (range x)).trans
    (sum_le_sum (g:=fun i : ℕ => (f i-f (i+1))*E) (fun i hi => by
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (dec (Nat.le_succ i))),neg_sub]
      exact mul_le_mul_of_nonneg_left (partials i (mem_range.mp hi).le) (sub_nonneg.mpr (dec (Nat.le_succ i)))))
  have telescopes (z : ℕ) : ∑ i ∈ range z,(f i-f (i+1))*E = (f 0-f z)*E := by
    rw [←sum_mul]
    congr 1
    induction z with
    | zero => simp
    | succ n h => rw [sum_range_succ,h];ring
  rw [telescopes] at tail
  exact (abs_sub _ _).trans ((add_le_add top tail).trans_eq (by ring))

def reciprocalPrimeWeight (n : ℕ) : ℝ := (Real.log (max n 2 : ℕ))⁻¹

theorem reciprocal_weight_nonneg (n : ℕ) : 0 ≤ reciprocalPrimeWeight n := by
  apply inv_nonneg.mpr
  apply log_nonneg
  exact_mod_cast (le_trans (by decide : 1 ≤ 2) (le_max_right n 2))

theorem reciprocal_weight_antitone : Antitone reciprocalPrimeWeight := by
  intro m n h
  apply inv_anti₀
  · apply log_pos
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (le_max_right m 2))
  · exact log_le_log (by positivity) (by exact_mod_cast max_le_max_right 2 h)

#print axioms abel_prefix_bound
#print axioms reciprocal_weight_antitone
end
end Arxiv.«2211.10788».PrimeRotation
