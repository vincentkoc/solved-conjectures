import CunninghamJonesOrdinaryUnitEquation
import Mathlib.NumberTheory.Height.NumberField

/-! Archimedean separation for ordinary units at the places above 2 and 3.
The corrected Győry (2019), Proposition 5, at α=1 supplies the displayed input. -/
namespace CunninghamChain.JonesUnitEquations
open NumberField Height Real
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def ArchimedeanInput (σ : K →+* ℂ) (N : ℕ) : Prop :=
  ∀ u : K,∀ hu : u≠0,Units.mk0 u hu∈(finitePlaces K).unit K → u≠1 →
    -(N:ℝ)*max 1 (log (2*logHeight₁ u))≤log ‖σ u-1‖

theorem unit_separation {σ : K →+* ℂ} {N : ℕ} (input : ArchimedeanInput σ N)
    {u : K} (hu : u≠0) (unit : Units.mk0 u hu∈(finitePlaces K).unit K) (ne : u≠1) :
    1≤‖σ u-1‖*(2+2*logHeight₁ u)^(2*N) := by
  have nz : 0<‖σ u-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>ne (σ.injective (h.trans σ.map_one.symm))))
  let h:=logHeight₁ u
  have h0 : 0≤h:=zero_le_logHeight₁ _
  have pos : 0<2+2*h := by linarith
  have lg : log 2 ≤ log (2+2*h) := log_le_log (by norm_num) (by linarith)
  have half := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have lg0 : 0≤log (2+2*h) := log_nonneg (by linarith)
  have x : log (2*h) ≤ log (2+2*h) := by
    rcases eq_or_lt_of_le h0 with eq|lt
    · rw [←eq,mul_zero,log_zero,add_zero];exact log_nonneg (by norm_num)
    · exact log_le_log (by positivity) (by linarith)
  have mx : max 1 (log (2*h))≤2*log (2+2*h) := max_le (by norm_num at half;linarith) (by linarith)
  have lower:=input u hu unit ne
  change -(N:ℝ)*max 1 (log (2*h))≤_ at lower
  apply (Real.log_nonneg_iff (mul_pos nz (pow_pos pos _))).mp
  rw [Real.log_mul nz.ne' (pow_pos pos _).ne',Real.log_pow]
  push_cast
  change 0≤log ‖σ u-1‖+2*(N:ℝ)*log (2+2*h)
  nlinarith only [lower,mul_nonneg (show 0≤(N:ℝ) by positivity) (sub_nonneg.mpr mx)]

#print axioms unit_separation
end
end CunninghamChain.JonesUnitEquations
