import ThetaHardyLatticeAlmostSure
import ThetaConditionalHaar
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! An explicit Borel decoder of the centered theta limit from the full positive-degree lattice. -/
noncomputable section
open Finset Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyLatticeDecoder
open ThetaHardyBinomialWeights ThetaHardyBinomialSamples ThetaHardyPowerFunction ThetaHardyPowerReflection
open ThetaDiagonalConstant ThetaHardyEndpointIdentification ThetaHardyEndpointDenominators
open ThetaCharacterPrimeMeans ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans

def readings (d : ℝ) (x : G) (j : ℕ) := mark (degree d j) x
def polynomial (k : ℕ) (d : ℝ) (z : ℕ → ℝ) :=
  ∑ j∈range k,coefficient k j*(z j-center (degree d j))
def decode (d : ℝ) (z : ℕ → ℝ) := diagonalConstant+limUnder atTop (fun k => polynomial k d z)

lemma continuous_readings {d : ℝ} (hd : 0<d) : Continuous (readings d) :=
  continuous_pi (fun j => continuous_mark (degree_pos hd j))

theorem measurable_decoder (d : ℝ) : Measurable (decode d) := by
  have h (k : ℕ) : Continuous (polynomial k d) := by
    unfold polynomial
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul ((continuous_apply j).sub continuous_const))
  exact measurable_const.add (StronglyMeasurable.limUnder (fun k => (h k).stronglyMeasurable)).measurable

theorem decodes {d : ℝ} (hd : 0<d) :
    (fun x => decode d (readings d x))=ᵐ[haar](fun x => diagonalConstant+endpoint x) := by
  filter_upwards [ThetaHardyLatticeAlmostSure.recovers hd] with x hx
  unfold decode
  exact congrArg (diagonalConstant+·) hx.limUnder_eq

theorem represents {d : ℝ} (hd : 0<d) :
    ∃ F : G →₁[haar] ℝ,Represents residual F ∧ (fun x => F x)=ᵐ[haar](fun x => decode d (readings d x)) := by
  have lip : LipschitzWith 1 (fun y : ℝ => diagonalConstant+y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp
  obtain ⟨F,hF,hx⟩ := ThetaConditionalHaar.composed ThetaHardyEndpointIdentification.represents lip
  refine ⟨F,?_,?_⟩
  · simpa only [ThetaHardyEndpointIdentification.original,add_sub_cancel] using hF
  · filter_upwards [hx,asL1_ae endpoint,decodes hd] with x h₁ h₂ h₃
    exact h₁.trans ((congrArg (diagonalConstant+·) h₂).trans h₃.symm)

def law {d : ℝ} (hd : 0<d) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨haar,inferInstance⟩ : ProbabilityMeasure G)
    (f:=fun x => decode d (readings d x)) ((measurable_decoder d).comp (continuous_readings hd).measurable).aemeasurable

theorem prime_law (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) :
    Tendsto (empirical residual) atTop (𝓝 (law hd)) := by
  obtain ⟨F,hF,hx⟩ := represents hd
  have eq : haarLaw F=law hd := by
    apply Subtype.ext
    change haar.map (fun x => F x)=haar.map (fun x => decode d (readings d x))
    exact Measure.map_congr hx
  exact eq ▸ empirical_tendsto hAP hF

#print axioms measurable_decoder
#print axioms decodes
#print axioms represents
#print axioms prime_law
end Arxiv.«2501.03234».ThetaHardyLatticeDecoder
