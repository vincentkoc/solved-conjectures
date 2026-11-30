import Green55TwistedConvolutionFormula
import Green55PartialFourierMass

/-! # The sharp counting-measure bound for the split twisted correlation -/

open Finset Green55SplitPhaseCharacters Green55TriangleHilbertSchmidt
  Green55TwistedConvolutionFormula Green55PartialFourierMass

namespace Green55TwistedSquareBound

variable {p m : ℕ} [NeZero p]

theorem mass_nonneg {U W : Type*} [Fintype U] [Fintype W] (A : U → W → ℂ) :
    0 ≤ squareMass A := by unfold squareMass; positivity

theorem square_bound (A B C : V p m → V p m → ℂ) :
    ‖twisted A B C‖^2 ≤ (Fintype.card (V p m) : ℝ) * squareMass A * squareMass B * squareMass C := by
  let d : ℝ := Fintype.card (V p m)
  have hd : 0 < d := by dsimp [d]; positivity
  have h := triangle (fun i k => transform (A (i-k)) i) (fun j k => transform (B (j-k)) (-j))
    (fun i j => transform (C (i-j)) (-i))
  have hA := array_mass A (Equiv.refl _)
  have hB := array_mass B (Equiv.neg _)
  have hC := array_mass C (Equiv.neg _)
  simp only [Equiv.refl_apply,Equiv.neg_apply] at hA hB hC
  rw [triangle_formula,hA,hB,hC,norm_mul,Complex.norm_natCast] at h
  change d * ‖twisted A B C‖ ≤ Real.sqrt (d*squareMass C) *
    (Real.sqrt (d*squareMass A) * Real.sqrt (d*squareMass B)) at h
  have h2 := pow_le_pow_left₀ (mul_nonneg hd.le (norm_nonneg _)) h 2
  simp only [mul_pow,Real.sq_sqrt (mul_nonneg hd.le (mass_nonneg A)),
    Real.sq_sqrt (mul_nonneg hd.le (mass_nonneg B)),
    Real.sq_sqrt (mul_nonneg hd.le (mass_nonneg C))] at h2
  apply (mul_le_mul_iff_right₀ (show 0 < d^2 by positivity)).mp
  calc
    _ ≤ _ := h2
    _ = _ := by dsimp [d]; ring

end Green55TwistedSquareBound

#print axioms Green55TwistedSquareBound.mass_nonneg
#print axioms Green55TwistedSquareBound.square_bound
