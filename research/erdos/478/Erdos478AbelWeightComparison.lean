import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Comparing weighted sums from eventual bounds on their partial sums -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real
noncomputable section

theorem buffered_prefix (f : ℕ → ℝ) (h : ∀ᶠ n in atTop, 0≤f n) :
    ∃ C : ℝ, ∀ n, 0≤C+f n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C := ∑ j∈range N, |f j|
  have cp : 0≤C := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨C,fun n => ?_⟩
  by_cases hi : N≤n
  · exact add_nonneg cp (hN n hi)
  · have hn : |f n|≤C := single_le_sum (f:=fun j => |f j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
    linarith [neg_abs_le (f n)]

/-- An eventual order of partial sums is preserved by every decreasing nonnegative
weight up to an additive constant independent of the truncation. -/
theorem weighted_prefix {a b w : ℕ → ℝ} (anti : Antitone w) (nn : ∀ n, 0≤w n)
    (h : ∀ᶠ n in atTop, (∑ i∈range n, b i)≤∑ i∈range n, a i) :
    ∃ E : ℝ, ∀ n, (∑ i∈range n, b i*w i)≤(∑ i∈range n, a i*w i)+E := by
  let D (n : ℕ) := (∑ i∈range n, a i)-(∑ i∈range n, b i)
  obtain ⟨C,non⟩ := buffered_prefix D (h.mono fun _ hn => sub_nonneg.mpr hn)
  have strong (n : ℕ) : (∑ i∈range n, b i*w i)+(C+D n)*w n≤(∑ i∈range n, a i*w i)+C*w 0 := by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      have less := mul_le_mul_of_nonneg_left (anti (Nat.le_succ n)) (non (n+1))
      have step : D (n+1)=D n+a n-b n := by simp only [D,sum_range_succ]; ring
      rw [step] at less ⊢
      simp only [sum_range_succ]
      linarith only [ih,less]
  exact ⟨C*w 0,fun n => (le_add_of_nonneg_right (mul_nonneg (non n) (nn n))).trans (strong n)⟩

def logWeight (x : ℝ) := (x*log x)⁻¹

theorem logWeight_anti : AntitoneOn logWeight (Set.Ici 2) := by
  intro x hx y hy le
  have px : 1<x := by have := Set.mem_Ici.mp hx; linarith
  apply inv_anti₀ (mul_pos (by linarith) (log_pos px))
  exact mul_le_mul le (log_le_log (by linarith) le) (log_pos px).le (by linarith)

theorem logWeight_integral {a b : ℝ} (ha : 2≤a) (hab : a≤b) :
    ∫ x in a..b, logWeight x = log (log b)-log (log a) := by
  have ineq {x} (hx : x∈Set.uIcc a b) : 1<x := by
    rw [Set.uIcc_of_le hab] at hx
    linarith [hx.1]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    have lx := log_pos (ineq hx)
    have dx := (Real.hasDerivAt_log lx.ne').comp x (Real.hasDerivAt_log (by linarith [ineq hx] : x≠0))
    simpa only [Function.comp_def,logWeight,mul_inv_rev] using dx
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    have x0 : x≠0 := by linarith [ineq hx]
    exact ((continuousAt_id.mul (continuousAt_log x0)).inv₀
      (mul_ne_zero x0 (log_pos (ineq hx)).ne')).continuousWithinAt

/-- The weight sum differs from log log by a bounded quantity at both endpoints. -/
theorem shifted_weight_bounds (n : ℕ) :
    log (log (4+n))-log (log 4)≤(∑ i∈range n, logWeight (4+i)) ∧
    (∑ i∈range n, logWeight (4+i))≤log (log (3+n))-log (log 3) := by
  have ant (x : ℝ) (hx : 2≤x) : AntitoneOn logWeight (Set.Icc x (x+n)) :=
    logWeight_anti.mono (fun _ h => hx.trans h.1)
  constructor
  · rw [← logWeight_integral (a:=4) (b:=4+n) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])]
    exact (ant 4 (by norm_num)).integral_le_sum
  · have bound := (ant 3 (by norm_num)).sum_le_integral
    rw [logWeight_integral (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])] at bound
    convert bound using 2 with i
    push_cast
    ring_nf

#print axioms buffered_prefix
#print axioms weighted_prefix
#print axioms logWeight_integral
#print axioms shifted_weight_bounds
end
end Erdos478.CollisionPatterns
