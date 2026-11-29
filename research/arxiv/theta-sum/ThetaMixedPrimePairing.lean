import ThetaAllPrimitiveTwistCancellation
import ThetaHaarPrimeWitness
import ThetaVarianceExhaustion

/-! The mixed ordinary-prime Fourier pairing with a fixed character, including imprimitive levels. -/
namespace Arxiv.«2501.03234».ThetaMixedPrimePairing
open Finset Filter Topology Complex DirichletCharacter ThetaPrimitiveSpectrum ThetaLevelCoefficients
open ThetaDirichletRows ThetaNaturalPrimeMeans ThetaVarianceExhaustion ThetaConductorPolynomials
open ThetaCoprimeCharacterTensor ThetaPrimitiveMomentLower ThetaFiniteProjection
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} [NeZero m] (η : DirichletCharacter ℂ m)

local instance cond : NeZero η.conductor := ⟨η.conductor_ne_zero⟩

def mode (P : Poly) (p : ℕ) := ThetaMixedGaussCancellation.series η.primitiveCharacter P p

theorem cancels (hAP : ProgressionMangoldt) (hne : η≠1) (P : Poly) :
    Tendsto (primeMeanC (mode η P)) atTop (𝓝 0) := by
  have hn : η.primitiveCharacter≠1 := by
    intro eq
    apply hne
    rw [←η.changeLevel_primitiveCharacter,eq,map_one]
  exact ThetaAllPrimitiveTwistCancellation.original hAP η.primitiveCharacter_isPrimitive hn P

private theorem primitive_eq {n : ℕ} (hp : n.Prime) (hn : m < n) :
    symbol η.primitiveCharacter n=symbol η n := by
  have H := η.primitiveCharacter_apply_of_isCoprime (a:=(n:ℤ))
    (by exact_mod_cast Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h => hn.not_ge (Nat.le_of_dvd (NeZero.pos m) h)))
  simpa using H

theorem paired (hAP : ProgressionMangoldt) {p : ℕ} [Fact p.Prime] (P : Poly) :
    Tendsto (primeMeanC (fun n => symbol η n*(centered n:ℂ)*
      conj (model (ThetaPrimeFourierWitness.coefficient (p:=p) P) n))) atTop
      (𝓝 (∑ χ∈good p,ThetaLevelCoefficients.value (tensor η.primitiveCharacter χ)*
        conj (ThetaGaussAmplitudePhase.multiplier χ*eval χ P))) := by
  classical
  have L (χ : DirichletCharacter ℂ p) :
      Tendsto (primeMeanC (fun n => (symbol η n*(centered n:ℂ))*symbol χ n)) atTop
        (𝓝 (ThetaLevelCoefficients.value (tensor η.primitiveCharacter χ))) := by
    apply replace_at_primes _ (coefficient_limit (tensor η.primitiveCharacter χ) hAP)
    filter_upwards [eventually_gt_atTop m] with n hn hp
    rw [show symbol (tensor η.primitiveCharacter χ) n=symbol η.primitiveCharacter n*symbol χ n from natValue ..,
      primitive_eq η hp hn];ring
  have T := pairing (fun n => symbol η n*(centered n:ℂ)) _ (ThetaPrimeFourierWitness.coefficient P) L
  convert T using 2
  simp only [ThetaPrimeFourierWitness.coefficient,apply_ite conj,map_zero,mul_ite,mul_zero,←sum_filter]
  congr 1;ext;simp

theorem scaled (hAP : ProgressionMangoldt) {p : ℕ} [Fact p.Prime] (P : Poly) :
    Tendsto (primeMeanC (fun n => ((p:ℂ)^2*symbol η n)*(centered n:ℂ)*
      conj (model (ThetaPrimeFourierWitness.coefficient (p:=p) P) n))) atTop (𝓝 (mode η P p)) := by
  have T := (paired η hAP P (p:=p)).const_mul ((p:ℂ)^2)
  rw [mode,ThetaMixedGaussCancellation.series,dif_pos (Fact.out (p:=p.Prime)),ThetaMixedGaussCancellation.pair]
  apply T.congr;intro X
  simp only [primeMeanC,←mul_div_assoc,mul_sum]
  congr 1;apply sum_congr rfl;intro n _;ring

#print axioms cancels
#print axioms paired
#print axioms scaled
end
end Arxiv.«2501.03234».ThetaMixedPrimePairing
