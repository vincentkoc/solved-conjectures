import ThetaPolynomialGaussTest
import ThetaPrimeAmplitudeApproximation

/-! The fixed character polynomials approximating the true amplitude give bounded additive tests. -/
namespace Arxiv.«2501.03234».ThetaAmplitudeGaussModel
open Finset Filter Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaPrimeAmplitudeModel
open ThetaConductorPolynomials ThetaOddCharacterMean ThetaPrimeGaussTest ThetaPolynomialGaussTest
open scoped ZMod ComplexConjugate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def gaussTest (f : DirichletCharacter ℂ p → ℂ) (x : (ZMod p)ˣ) :=
  (∑ χ∈oddChars p,(phase x χ*gaussSum χ ZMod.stdAddChar)*f χ)/(p.totient:ℂ)

theorem unit_bound (x b : (ZMod p)ˣ) :
    ‖∑ χ∈oddChars p,(phase x χ*gaussSum χ ZMod.stdAddChar)*phase b χ‖ ≤ p.totient := by
  have H := ThetaPrimeGaussTest.bound (x*b)
  change ‖∑ χ∈oddChars p,phase (x*b) χ*gaussSum χ ZMod.stdAddChar‖ ≤ p.totient at H
  simpa only [phase_mul,mul_right_comm _ (gaussSum _ _)] using H

theorem monomial_bound (i : Index) (x : (ZMod p)ˣ) :
    ‖∑ χ∈oddChars p,(phase x χ*gaussSum χ ZMod.stdAddChar)*monomial χ i‖ ≤ p.totient := by
  let a : ZMod p := (i.1:ℕ)
  let b : ZMod p := (i.2:ℕ)
  by_cases ha : IsUnit a
  · by_cases hb : IsUnit b
    · let u := ha.unit⁻¹*hb.unit
      have E (χ : DirichletCharacter ℂ p) : monomial χ i=phase u χ := by
        change χ a*conj (χ b)=_
        rw [show u=ha.unit⁻¹*hb.unit from rfl,phase_mul]
        simp only [phase,ZMod.inv_coe_unit,inv_inv,IsUnit.unit_spec]
        change χ a*star (χ b)=χ a*χ b⁻¹
        rw [MulChar.star_apply',MulChar.inv_apply_eq_inv']
        have eq := congrArg χ (inv_mul_cancel₀ (isUnit_iff_ne_zero.mp hb))
        rw [map_mul,map_one] at eq
        exact congrArg (fun z => χ a*z) (inv_eq_of_mul_eq_one_left eq)
      simpa only [E] using unit_bound x u
    · have z (χ : DirichletCharacter ℂ p) : monomial χ i=0 := by
        change χ a*conj (χ b)=0;simp [MulChar.map_nonunit χ hb]
      simp [z]
  · have z (χ : DirichletCharacter ℂ p) : monomial χ i=0 := by
      change χ a*conj (χ b)=0;simp [MulChar.map_nonunit χ ha]
    simp [z]

def size (P : Poly) := ∑ i∈P.coeff.support,‖P.coeff i‖

theorem bounded (P : Poly) (x : (ZMod p)ˣ) : ‖gaussTest (fun χ => eval χ P) x‖ ≤ size P := by
  classical
  rw [gaussTest,norm_div,norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos p)))]
  have E : (∑ χ∈oddChars p,(phase x χ*gaussSum χ ZMod.stdAddChar)*eval χ P)=
      ∑ i∈P.coeff.support,P.coeff i*(∑ χ∈oddChars p,(phase x χ*gaussSum χ ZMod.stdAddChar)*monomial χ i) := by
    simp only [expansion,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro χ _;ring
  rw [E,size,sum_mul]
  exact (norm_sum_le ..).trans (sum_le_sum (fun i _ => by rw [norm_mul];exact mul_le_mul_of_nonneg_left (monomial_bound i x) (norm_nonneg _)))

theorem approximate {ε : ℝ} (he : 0 < ε) : ∃ P : Poly, ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    (2*(∑ χ∈good p,‖target χ-eval χ P‖^2) ≤ ε*p.totient) ∧
    ∀ x : (ZMod p)ˣ, ‖gaussTest (fun χ => eval χ P) x‖ ≤ size P := by
  obtain ⟨P,h⟩ := ThetaPrimeAmplitudeApproximation.original he
  exact ⟨P,h.mono (fun _ hp inst => ⟨@hp inst,ThetaAmplitudeGaussModel.bounded P⟩)⟩

#print axioms monomial_bound
#print axioms bounded
#print axioms approximate
end
end Arxiv.«2501.03234».ThetaAmplitudeGaussModel
