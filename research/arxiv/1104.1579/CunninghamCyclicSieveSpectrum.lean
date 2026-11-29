import Mathlib

/-! Fourier energy and period restrictions for finite cyclic sieves. -/

namespace CunninghamChain.CyclicSieve

open Finset ZMod
open scoped ComplexConjugate

private lemma conj_character {M : ℕ} [NeZero M] (x : ZMod M) :
    conj (stdAddChar x) = stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, stdAddChar_apply]
  exact (Circle.coe_inv_eq_conj _).symm.trans (Circle.coe_inv _)

/-- Parseval with the normalized synthesis coefficients of a function on a cyclic group. -/
theorem inverse_energy {M : ℕ} [NeZero M] (f : ZMod M → ℂ) :
    (M:ℝ) * ∑ h : ZMod M, ‖dft.symm f h‖^2 = ∑ x : ZMod M, ‖f x‖^2 := by
  let a := dft.symm f
  have inv (h : ZMod M) : (M:ℂ)*a h = ∑ x, stdAddChar (x*h)*f x := by
    dsimp only [a]
    rw [invDFT_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M)), one_mul]
    simp only [smul_eq_mul]
  have synth (x : ZMod M) : ∑ h, stdAddChar (-(h*x))*a h = f x := by
    simpa only [dft_apply,smul_eq_mul] using congrFun (dft.apply_symm_apply f) x
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj, mul_sum]
  change ∑ h, (M:ℂ)*(a h*conj (a h)) = _
  calc
    _ = ∑ h, ∑ x, (stdAddChar (x*h)*f x)*conj (a h) := by
      apply sum_congr rfl; intro h _
      rw [← mul_assoc,inv,sum_mul]
    _ = ∑ x, f x * conj (∑ h, stdAddChar (-(h*x))*a h) := by
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      rw [map_sum,mul_sum]
      apply sum_congr rfl; intro h _
      rw [map_mul (starRingEnd ℂ),conj_character,neg_neg,mul_comm h x]
      ring
    _ = _ := by simp only [synth]

/-- A nonzero synthesis coefficient of a periodic function has order dividing its period. -/
theorem frequency_divides {M : ℕ} [NeZero M] (f : ZMod M → ℂ) (d : ℕ)
    (period : ∀ x, f (x+(d:ZMod M))=f x) (h : ZMod M) (live : dft.symm f h ≠ 0) :
    M ∣ h.val*d := by
  let S := ∑ x : ZMod M, stdAddChar (x*h)*f x
  have nz : S ≠ 0 := by
    intro eq
    apply live
    rw [invDFT_apply,smul_eq_mul]
    change (M:ℂ)⁻¹*S=0
    rw [eq,mul_zero]
  have same : stdAddChar ((d:ZMod M)*h) * S = S := by
    calc
      _ = ∑ x : ZMod M, stdAddChar ((x+(d:ZMod M))*h)*f (x+(d:ZMod M)) := by
        dsimp only [S]; rw [mul_sum]
        apply sum_congr rfl; intro x _
        rw [period,add_mul,AddChar.map_add_eq_mul]; ring
      _ = S := Equiv.sum_comp (Equiv.addRight (d:ZMod M)) (fun x => stdAddChar (x*h)*f x)
  have one : stdAddChar ((d:ZMod M)*h) = 1 := (mul_right_cancel₀ nz (same.trans (one_mul S).symm))
  have zero := injective_stdAddChar (one.trans (AddChar.map_zero_eq_one _).symm)
  apply (natCast_eq_zero_iff ..).mp
  simpa [mul_comm] using zero

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.inverse_energy
#print axioms CunninghamChain.CyclicSieve.frequency_divides
