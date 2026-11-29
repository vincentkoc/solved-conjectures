import ThetaPrimeUnitLifts

/-! The empirical probability measure of paired profinite prime lifts and canonical theta residuals. -/
noncomputable section
open Filter Topology MeasureTheory Set Finset
namespace Arxiv.«2501.03234».ThetaLiftedPrimeMeasures
open ThetaPrimeUnitLifts ThetaPrimeUnitNeighborhoods ThetaProfiniteUnits ThetaPrimeLaw
open ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans

abbrev Sample (X : ℕ) := ↥(Nat.primesLE (max X 2))
local instance (X : ℕ) : Nonempty (Sample X) :=
  ⟨⟨2,Nat.mem_primesLE.mpr ⟨le_max_right ..,Nat.prime_two⟩⟩⟩

def empirical {E : Type*} [MeasurableSpace E] (f : ℕ → E) (X : ℕ) : ProbabilityMeasure E :=
  ProbabilityMeasure.map (Ω':=E) (⟨(PMF.uniformOfFintype (Sample X)).toMeasure,inferInstance⟩ : ProbabilityMeasure (Sample X))
    (f:=fun p : Sample X => f p.val) (measurable_of_countable _).aemeasurable

def sample (p : ℕ) := (point p,residual p)
def joint := empirical sample

lemma integral {E : Type*} [MeasurableSpace E] {X : ℕ} (hX : 2≤X) (f : ℕ → E)
    {φ : E → ℝ} (hm : Measurable φ) : (∫ x,φ x ∂(empirical f X))=primeMean (fun p => φ (f p)) X := by
  change (∫ x,φ x ∂Measure.map (fun p : Sample X => f p.val) (PMF.uniformOfFintype (Sample X)).toMeasure)=_
  rw [integral_map (measurable_of_countable _).aemeasurable hm.aestronglyMeasurable]
  change (∫ p : Sample X,φ (f p.val) ∂(PMF.uniformOfFintype _).toMeasure)=_
  rw [PMF.integral_eq_sum]
  have hs : (∑ p : Sample X,φ (f p.val))=∑ p ∈ Nat.primesLE (max X 2),φ (f p) :=
    Finset.sum_attach (Nat.primesLE (max X 2)) (fun p => φ (f p))
  simp only [PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    ←mul_sum,hs,Sample,Fintype.card_coe,max_eq_left hX,Nat.primesLE_card_eq_primeCounting,primeMean,div_eq_inv_mul]

lemma event {E : Type*} [MeasurableSpace E] {X : ℕ} (hX : 2≤X) (f : ℕ → E)
    {V : Set E} (hm : MeasurableSet V) :
    (empirical f X : Measure E).real V=primeMean (fun p => V.indicator (fun _ => (1:ℝ)) (f p)) X := by
  rw [← integral_indicator_one hm]
  exact integral hX f (measurable_one.indicator hm)

theorem replace_mean {f g : ℕ → ℝ} {L : ℝ} (h : Tendsto (primeMean f) atTop (𝓝 L))
    (he : ∀ᶠ p : ℕ in atTop,p.Prime → g p=f p) : Tendsto (primeMean g) atTop (𝓝 L) := by
  have z : Tendsto (primeMean (fun p => g p-f p)) atTop (𝓝 0) := by
    apply prime_mean_of_convergence
    intro ε hε
    filter_upwards [he] with p hp prime
    simp [hp prime,hε]
  have H := z.add h
  rw [zero_add] at H
  apply H.congr'
  filter_upwards with X
  rw [← mean_add]
  congr 1
  funext p
  exact sub_add_cancel ..

#print axioms event
#print axioms replace_mean
end Arxiv.«2501.03234».ThetaLiftedPrimeMeasures
