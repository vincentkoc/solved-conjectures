import ThetaPrimeClassThresholds
import ThetaMaximalClassVariance

/-! Quantitative convergence of all large-prime-modulus theta laws and exact order
of the largest variance across classes detectable with a single Lipschitz test. -/
namespace Arxiv.«2501.03234».ThetaLargePrimeClassLaws
open Filter Topology MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeAmplitudeLimit ThetaShortConditionalLaw ThetaMaximalClassVariance
open ThetaPrimeConductorProduct ThetaPrimeDivisibleMass
noncomputable section

def estimates (hAP : ProgressionMangoldt) (F : G →₁[haar] ℝ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (u : (ZMod q)ˣ),
    let μ := law F (positive hAP (NeZero.pos q) (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u))
    (∀ φ : ℝ → ℝ,LipschitzWith 1 φ →
      |(∫ x,φ x ∂μ)-(∫ x,φ x ∂(haarLaw F))| ≤ ThetaPrimeClassTransport.radius q) ∧
    levyProkhorovDist (μ : Measure ℝ) (haarLaw F) ≤ ThetaPrimeClassLawDistance.bound q

theorem original (hAP : ProgressionMangoldt) :
    ∃ F : G →₁[haar] ℝ,Represents (fun p : ℕ => (S p:ℝ)/p-Real.log p/2) F ∧ estimates hAP F ∧
      (∀ ε : ℝ,0 < ε → ∀ᶠ q : ℕ in primes,
        constant-ε < (q:ℝ)^2*best hAP F q ∧ (q:ℝ)^2*best hAP F q < constantSum+ε) ∧
      (∀ ε : ℝ,0 < ε → ∀ᶠ q : ℕ in primes,∀ᶠ X : ℕ in atTop,∀ r : ℕ,r<q → r.Coprime q → ∀ t : ℝ,
        |ThetaAtomlessClassLaws.frequency q r (Set.Iic t) X-ThetaAtomlessResidualLaw.frequency (Set.Iic t) X| < ε) := by
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  refine ⟨F,hF,?_,fun _ he => ThetaMaximalClassVariance.original hAP hF he,
    fun _ he => ThetaPrimeClassThresholds.original hAP he⟩
  intro q hq u
  exact ⟨fun _ h => ThetaPrimeClassTransport.real_bias hAP hF hq.out u h,
    ThetaPrimeClassLawDistance.original hAP hF hq.out u⟩

#print axioms original
end
end Arxiv.«2501.03234».ThetaLargePrimeClassLaws
