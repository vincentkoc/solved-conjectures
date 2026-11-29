import Erdos478AmbiguousModulusClasses
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A subpower loss in the total budget for decoding failures -/
namespace Erdos478.ModularDecoding
open Finset Real Filter
noncomputable section

theorem real_budget_growth {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ h : ℕ,0<h →
      (5*h*h.sqrt*gapDivisors h:ℕ)≤C*(h:ℝ)^(3/2+ε:ℝ) := by
  obtain ⟨c,hc,divisors⟩ := uniform_divisor_bound he
  refine ⟨5*c,by positivity,?_⟩
  intro h hh
  have pos : 0<(h:ℝ) := by exact_mod_cast hh
  have root : (h.sqrt:ℝ)≤(h:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' h)
  push_cast
  calc
    _ ≤ (5*(h:ℝ)*(h:ℝ)^(1/2:ℝ))*(c*(h:ℝ)^ε) := by gcongr;exact divisors h hh
    _ = _ := by
      rw [show (3/2+ε:ℝ)=1+1/2+ε by ring,rpow_add pos,rpow_add pos,rpow_one]
      ring

theorem negligible_budget {ε η : ℝ} (he : 0<ε) (heta : 0<η) :
    ∀ᶠ h : ℕ in atTop,
      (5*h*h.sqrt*gapDivisors h:ℕ)<η*(h:ℝ)^(3/2+ε:ℝ) := by
  let d := ε/2
  have hd : 0<d := half_pos he
  obtain ⟨C,hC,bound⟩ := real_budget_growth hd
  have grow := ((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (C/η)
  filter_upwards [grow,eventually_ge_atTop (1:ℕ)] with h pay hh
  change C/η<(h:ℝ)^d at pay
  have pos : 0<(h:ℝ) := by exact_mod_cast hh
  have small : C<η*(h:ℝ)^d := by simpa only [mul_comm η] using (div_lt_iff₀ heta).mp pay
  calc
    _ ≤ C*(h:ℝ)^(3/2+d:ℝ) := bound h hh
    _ < (η*(h:ℝ)^d)*(h:ℝ)^(3/2+d:ℝ) := mul_lt_mul_of_pos_right small (rpow_pos_of_pos pos _)
    _ = _ := by rw [mul_assoc,←rpow_add pos];congr 2;dsimp [d];ring

#print axioms real_budget_growth
#print axioms negligible_budget
end
end Erdos478.ModularDecoding
