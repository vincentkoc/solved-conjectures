import ThetaCoprimeGaussPhase
import ThetaGaussAmplitudePhase
import ThetaRamifiedCharacterMean
import ThetaConductorFibers

/-! Separation of the moving prime phase in the signed primitive Fourier coefficient. -/
namespace Arxiv.«2501.03234».ThetaTensorArithmeticAmplitude
open Finset Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaConductorDecay ThetaCoprimeCharacterTensor
open ThetaPrimitiveSpectrum ThetaLevelCoefficients ThetaDirichletEuler ThetaRamifiedCharacterMean
noncomputable section

def multiplier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  I*χ⁻¹ 2*gaussSum χ⁻¹ ZMod.stdAddChar/((Real.pi:ℂ)*q*q.totient)

theorem signed {q : ℕ} [NeZero q] (ho : _root_.Odd q) (hq : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ∈good q) : value χ=multiplier χ*target χ := by
  obtain ⟨hod,hpr⟩ := (mem_good _).mp hχ
  have nz : χ (2:ZMod q)≠0 := ((ZMod.unitOfCoprime 2 ho.coprime_two_left).isUnit.map χ).ne_zero
  have two : (4*χ⁻¹ 2-2)*(1-χ 2/2)=χ⁻¹ 2*(2-χ 2)^2 := by
    rw [MulChar.inv_apply_eq_inv'];field_simp;ring
  rw [primitive_value χ hpr (ThetaOddCharacterMean.ne_one hod) ho,odd_closed_form χ hpr hod ho hq]
  unfold multiplier target
  rw [product_value]
  calc _ = I*((4*χ⁻¹ 2-2)*(1-χ 2/2))*gaussSum χ⁻¹ ZMod.stdAddChar*(LFunction χ 1)^2/
         ((Real.pi:ℂ)*q*q.totient)*(∏' r : Nat.Primes,(1+factor χ r/(((r:ℕ):ℂ)^2-1))) := by ring
       _ = _ := by rw [two];ring

variable {d p : ℕ} [NeZero d] [Fact p.Prime]

def fixed (η : DirichletCharacter ℂ d) := η⁻¹ 2*gaussSum η⁻¹ ZMod.stdAddChar/((d:ℂ)*d.totient)

theorem separate (hc : d.Coprime p) (η : DirichletCharacter ℂ d) (χ : DirichletCharacter ℂ p) :
    multiplier (tensor η χ)=η⁻¹ (p:ZMod d)*fixed η*χ⁻¹ (d:ZMod p)*ThetaGaussAmplitudePhase.multiplier χ := by
  rw [multiplier,ThetaCoprimeCharacterTensor.inv,ThetaCoprimeGaussPhase.original hc]
  have two := natValue η⁻¹ χ⁻¹ 2
  simp only [Nat.cast_ofNat] at two
  rw [two,Nat.totient_mul hc]
  simp only [ThetaGaussAmplitudePhase.multiplier,fixed,Nat.cast_mul]
  ring

#print axioms signed
#print axioms separate
end
end Arxiv.«2501.03234».ThetaTensorArithmeticAmplitude
