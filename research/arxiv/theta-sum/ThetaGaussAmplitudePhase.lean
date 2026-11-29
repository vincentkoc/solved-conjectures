import ThetaPrimeConductorLimit
import ThetaPrimeProductNumerical

/-! The complex Gauss phase of the true prime-conductor coefficient. -/
namespace Arxiv.«2501.03234».ThetaGaussAmplitudePhase
open Finset Filter Complex DirichletCharacter ThetaConductorDecay ThetaPrimitiveMomentLower
open ThetaPrimeAmplitudeModel ThetaPrimitiveSpectrum ThetaLevelCoefficients ThetaDirichletEuler
open scoped ZMod
noncomputable section

def multiplier {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) :=
  I*χ⁻¹ 2*gaussSum χ⁻¹ ZMod.stdAddChar/((Real.pi:ℂ)*p*p.totient)

theorem formula {p : ℕ} [Fact p.Prime] (hp : _root_.Odd p) (χ : DirichletCharacter ℂ p) (hχ : χ∈good p) :
    value χ=multiplier χ*target χ := by
  obtain ⟨ho,hp'⟩ := (mem_good _).mp hχ
  have h2 : (2:ZMod p)≠0 := by
    intro h
    have d : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have g := (Nat.dvd_prime Nat.prime_two).mp d
    rcases g with h|h
    · exact (Fact.out (p:=p.Prime)).ne_one h
    · rcases hp with ⟨k,hk⟩;omega
  have nz : χ (2:ZMod p)≠0 := ((isUnit_iff_ne_zero.mpr h2).map χ).ne_zero
  have two : (4*χ⁻¹ 2-2)*(1-χ 2/2)=χ⁻¹ 2*(2-χ 2)^2 := by
    rw [MulChar.inv_apply_eq_inv'];field_simp;ring
  rw [primitive_value χ hp' (ThetaOddCharacterMean.ne_one ho) hp,
    odd_closed_form χ hp' ho hp (Fact.out (p:=p.Prime)).one_lt]
  unfold multiplier target
  rw [product_value]
  calc _ = I*((4*χ⁻¹ 2-2)*(1-χ 2/2))*gaussSum χ⁻¹ ZMod.stdAddChar*(LFunction χ 1)^2/
         ((Real.pi:ℂ)*p*p.totient)*(∏' r : Nat.Primes,(1+factor χ r/(((r:ℕ):ℂ)^2-1))) := by ring
       _ = _ := by rw [two];ring

#print axioms formula
end
end Arxiv.«2501.03234».ThetaGaussAmplitudePhase
