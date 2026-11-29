import Green53TrimmedBasisVariance

/-! # A vanishing exceptional fraction for discarded readings at root scale -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Filter Topology Green53WalshSyndromeCounts Green53SparseFrameReadings Green53HeavyBasisWindows
open scoped Classical
variable {I:Type*} [Fintype I]

theorem tail_fraction {n:ℕ} (np:0<n) (b:I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c:I → V (Fin n)) (S:I → Finset (Fin n)) (a:ℝ) (ap:0<a) (H:ℕ)
    (bd:∀ i,((S i)ᶜ : Finset (Fin n)).card≤H) :
    ((dropped b c S (a*Real.sqrt n)).card:ℝ)/(2:ℝ)^n ≤
      ((Fintype.card I:ℝ)/a^2)*((H:ℝ)/n) := by
  have e := tail_energy b c S (a*Real.sqrt n) (mul_nonneg ap.le (Real.sqrt_nonneg _)) H (fun i => by
    convert bd i using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _)
  rw [Fintype.card_fin,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at e
  have dn : 0<(n:ℝ) := by exact_mod_cast np
  have two : 0<(2:ℝ)^n := by positivity
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ two (mul_pos (sq_pos_of_pos ap) dn)).mpr
  linarith only [e]

theorem vanishing_tail (b:(n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c:(n:ℕ) → I → V (Fin n)) (S:(n:ℕ) → I → Finset (Fin n)) (H:ℕ → ℕ)
    (a:ℝ) (ap:0<a) (bd:∀ n i, ((S n i)ᶜ : Finset (Fin n)).card≤H n)
    (little:Tendsto (fun n:ℕ => (H n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n:ℕ => ((dropped (b n) (c n) (S n) (a*Real.sqrt n)).card:ℝ)/(2:ℝ)^n) atTop (𝓝 0) := by
  have upper := little.const_mul ((Fintype.card I:ℝ)/a^2)
  rw [mul_zero] at upper
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ upper
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact tail_fraction hn _ _ _ _ ap _ (bd n)
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.tail_fraction
#print axioms Green53ExceptionalColumns.vanishing_tail
