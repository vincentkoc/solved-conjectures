import FormalConjectures.GreensOpenProblems.«84»
import Green84OddLagEnvelope

/-! Literal one-based Fourier sum and fourth moment in the Green 84 problem. -/

open Finset MeasureTheory Real Green84UnitCharacters Green84PairedSpectrum
open Green84OddLagEnvelope Green84ParityCovariance Green84
open scoped ExponentialSum

namespace Green84LiteralParityTests

noncomputable def coeff (f : ℕ → ℤ) (j : ℕ) : ℝ := f j

theorem literal (N : ℕ) (f : ℕ → ℤ) (x : ℝ) :
    fourierSum N f x=poly (Icc 1 N) (coeff f) x := by
  unfold fourierSum poly
  apply sum_congr rfl
  intro j _
  rw [wave_argument]
  simp only [coeff,Complex.ofReal_intCast,Int.cast_natCast,additiveChar]
  rw [show 2*π*((j:ℝ)*x)=2*π*(j:ℝ)*x by ring]

theorem sign_sq {N : ℕ} {f : ℕ → ℤ} (hf : IsSignOn N f) {j : ℕ} (hj : j ∈ Icc 1 N) :
    (coeff f j)^2=1 := by
  rcases hf j hj with h|h <;> simp [coeff,h]

theorem sign_energy {N : ℕ} {f : ℕ → ℤ} (hf : IsSignOn N f) :
    mean (power (Icc 1 N) (coeff f))=N := by
  rw [energy, sum_congr rfl (fun j hj => sign_sq hf hj)]
  simp [Nat.card_Icc]

noncomputable def fourth (N : ℕ) (f : ℕ → ℤ) : ℝ := ∫ x in (0:ℝ)..1,‖fourierSum N f x‖^4

theorem fourth_eq (N : ℕ) (f : ℕ → ℤ) :
    mean (fun x => (power (Icc 1 N) (coeff f) x)^2)=fourth N f := by
  simp only [mean,power,fourth,literal,← pow_mul]

theorem peak_fourth {N : ℕ} {f : ℕ → ℤ} (hf : IsSignOn N f) (K : ℝ)
    (peak : ∀ x : ℝ, ‖fourierSum N f x‖ ≤ K*√N) : fourth N f ≤ K^2*(N:ℝ)^2 := by
  let V := power (Icc 1 N) (coeff f)
  have cv : Continuous V := power_cont _ _
  have mass : mean V=N := sign_energy hf
  have h (x : ℝ) : (V x)^2 ≤ (K^2*N)*V x := by
    have a := peak x
    rw [literal] at a
    have hsq := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    change V x ≤ _ at hsq
    rw [sq]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have b := mean_mono (f:=fun x => (V x)^2) (cv.pow 2) (g:=fun x => (K^2*N)*V x) (continuous_const.mul cv) h
  rw [mean_mul,mass] at b
  rw [← fourth_eq]
  change mean (fun x => (V x)^2) ≤ _
  simpa only [mul_assoc,sq] using b

end Green84LiteralParityTests
