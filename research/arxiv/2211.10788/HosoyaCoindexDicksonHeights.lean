import HosoyaPrimeFieldTraceLifts
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Uniform complex height of Dickson coordinates at roots of the Fibonacci source polynomial. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Polynomial DicksonDivisors DicksonDivisors.PrimeFieldTrace
noncomputable section

theorem trace_power_height {w : ℂ} (tr : w+w⁻¹= -3) : ‖w‖≤4 := by
  by_cases small : ‖w‖≤1
  · linarith
  · have inv : ‖w⁻¹‖≤1 := by rw [norm_inv];exact inv_le_one_of_one_le₀ (le_of_not_ge small)
    have eq : w= -3 + -w⁻¹ := by linear_combination tr
    calc ‖w‖ = ‖(-3:ℂ)+ -w⁻¹‖ := congrArg norm eq
         _ ≤ ‖(-3:ℂ)‖+‖-w⁻¹‖ := norm_add_le _ _
         _ ≤ 4 := by rw [norm_neg,norm_neg];norm_num at inv ⊢;linarith

theorem dickson_small_coordinates {q i : ℕ} (iq : i≤q) {x : ℂ} (hx : D q x= -3) :
    ‖D i x‖≤8 := by
  obtain ⟨w,wn,rfl⟩ := lift_trace x
  rw [D_lift wn] at hx ⊢
  have bound (u : ℂ) (ht : u^q+(u^q)⁻¹= -3) : ‖u^i‖≤4 := by
    rw [norm_pow]
    by_cases low : ‖u‖≤1
    · exact (pow_le_one₀ (norm_nonneg _) low).trans (by norm_num)
    · apply (pow_le_pow_right₀ (le_of_not_ge low) iq).trans
      rw [←norm_pow]
      exact trace_power_height ht
  have inv : (w⁻¹)^q+((w⁻¹)^q)⁻¹= -3 := by simpa only [inv_pow,inv_inv,add_comm] using hx
  have both := add_le_add (bound w hx) (bound w⁻¹ inv)
  rw [inv_pow] at both
  exact (norm_add_le _ _).trans (by linarith)

#print axioms dickson_small_coordinates
end
end Arxiv.«2211.10788».CoindexDiscriminants
