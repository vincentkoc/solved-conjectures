import ThetaHaarPrimeWitness

/-! The second Haar moment of the bounded real witness is bounded by its complex Fourier energy. -/
namespace Arxiv.«2501.03234».ThetaPrimeWitnessEnergy
open Finset Filter Topology MeasureTheory Complex ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaHaarPrimeWitness ThetaPrimeFourierWitness ThetaLevelCoefficients ThetaPrimitiveMomentLower
open ThetaGaussAmplitudePhase ThetaConductorPolynomials ThetaPeriodMeans ThetaHaarFourierPairing ThetaFiniteProjection
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def cost (P : Poly) := (p:ℝ)^2*∑ χ∈good p,‖multiplier χ*eval χ P‖^2

def squareTest (P : Poly) (n : ℕ) : ℝ := ((p:ℝ)*test (ThetaPrimeFourierWitness.coefficient (p:=p) P) n)^2

theorem periodic (P : Poly) : OnMod p (squareTest (p:=p) P) := by
  intro n;simp only [squareTest,ThetaHaarFourierPairing.periodic _ n]

theorem cylinder_value (P : Poly) (x : G) :
    cylinder p (squareTest (p:=p) P) x=witness (p:=p) P x^2 := rfl

theorem bound (hAP : ProgressionMangoldt) (P : Poly) :
    (∫ x,witness (p:=p) P x^2 ∂haar) ≤ cost (p:=p) P := by
  classical
  let b := ThetaPrimeFourierWitness.coefficient (p:=p) P
  let : NeZero p.factorial := ⟨Nat.factorial_ne_zero _⟩
  have h := periodic_prime_mean hAP (onMod_lift (Nat.dvd_factorial (NeZero.pos p) le_rfl) (periodic (p:=p) P))
  rw [←integral_cylinder p,show (fun x => cylinder p (squareTest (p:=p) P) x)=(fun x => witness (p:=p) P x^2) from rfl] at h
  have T := (model_square b hAP).const_mul ((p:ℝ)^2)
  have Z := le_of_tendsto_of_tendsto' h T (fun X => by
    change primeMean _ X ≤ (p:ℝ)^2*primeMean _ X
    simp only [primeMean,←mul_div_assoc,mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum;intro q _
    rw [squareTest,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change (model b q).re^2 ≤ ‖model b q‖^2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (model b q)) 2)
  have B : (∑ χ,‖b χ‖^2)=∑ χ∈good p,‖multiplier χ*eval χ P‖^2 := by
    simp only [b,ThetaPrimeFourierWitness.coefficient,apply_ite norm,norm_zero,ite_pow,zero_pow (by decide : 2≠0),←sum_filter]
    congr 1;ext;simp
  exact Z.trans_eq (congrArg (fun t : ℝ => (p:ℝ)^2*t) B)

#print axioms cylinder_value
#print axioms bound
end
end Arxiv.«2501.03234».ThetaPrimeWitnessEnergy
