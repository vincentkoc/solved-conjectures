import Green31UnrestrictedDoubling

/-! # The XOR growth forced by the binary Sidon target in Green 31 -/

open scoped Pointwise
open Filter Green31UnrestrictedDoubling

namespace Green31WitnessGrowth

theorem doubling_at_target {n : ℕ} {S : Finset (𝔽₂ n)}
    (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n)))
    (hs : ((2:ℝ)^n)^(0.51:ℝ) ≤ S.card) :
    ((2:ℝ)^n)^(0.01:ℝ) * S.card ≤ 2*(S+S).card := by
  have hupper := doubling_bound hS
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow] at hs ⊢
  have hfac : Real.exp (((n:ℝ)*Real.log 2)*0.01) * Real.exp ((n:ℝ)/2*Real.log 2) =
      Real.exp (((n:ℝ)*Real.log 2)*0.51) := by rw [← Real.exp_add]; congr 1; ring
  apply (mul_le_mul_iff_left₀ (Real.exp_pos ((n:ℝ)/2*Real.log 2))).1
  calc
    _ = Real.exp (((n:ℝ)*Real.log 2)*0.51) * S.card := by rw [← hfac]; ring
    _ ≤ (S.card : ℝ)^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
    _ ≤ _ := by simpa [mul_comm,mul_left_comm,mul_assoc] using hupper

theorem every_witness (S : (n : ℕ) → Finset (𝔽₂ n))
    (hS : ∀ n, Green31.IsBinarySidon (S n : Set (𝔽₂ n)))
    (hs : ∀ᶠ n in atTop, ((2:ℝ)^n)^(0.51:ℝ) ≤ (S n).card) :
    ∀ᶠ n in atTop, ((2:ℝ)^n)^(0.01:ℝ) * (S n).card ≤ 2*(S n + S n).card :=
  hs.mono fun n hn => doubling_at_target (hS n) hn

#print axioms every_witness
end Green31WitnessGrowth
