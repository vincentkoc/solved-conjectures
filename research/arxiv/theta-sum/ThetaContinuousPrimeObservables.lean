import ThetaPrimeResidualGraphLaw
import ThetaPrimeStatisticTransfer
import Mathlib.MeasureTheory.Measure.Support

/-! Continuous profinite observables paired with the canonical residual have product support. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaContinuousPrimeObservables
open ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaPrimeUnitLifts ThetaLiftedPrimeMeasures ThetaResidualHaarGraph ThetaPrimeStatisticTransfer

variable {E : Type*} [MetricSpace E]

def image (g : G → E) (z : G×ℝ) := (g z.1,z.2)
lemma continuous_image {g : G → E} (hg : Continuous g) : Continuous (image g) :=
  (hg.comp continuous_fst).prodMk continuous_snd

variable [MeasurableSpace E] [BorelSpace E]

def law {g : G → E} (hg : Continuous g) (F : G →₁[haar] ℝ) : ProbabilityMeasure (E×ℝ) :=
  ProbabilityMeasure.map (graph F) (continuous_image hg).measurable.aemeasurable

theorem limit (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {g : G → E} (hg : Continuous g) {f : ℕ → E}
    (hc : ∀ ε : ℝ,0<ε → ∀ᶠ p : ℕ in atTop,p.Prime → dist (f p) (g (point p))<ε) :
    Tendsto (ThetaLiftedPrimeMeasures.empirical (fun p => (f p,residual p))) atTop (𝓝 (law hg F)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_image hg)).continuousAt.tendsto.comp
    (ThetaPrimeResidualGraphLaw.original hAP hF)
  have ideal : Tendsto (ThetaLiftedPrimeMeasures.empirical (image g ∘ sample)) atTop (𝓝 (law hg F)) := by
    apply h.congr'
    filter_upwards with X
    exact mapped sample (continuous_image hg).measurable X
  apply approximate _ ideal
  intro ε he
  filter_upwards [hc ε he] with p hp prime
  change dist (f p,residual p) (g (point p),residual p)<ε
  simpa [Prod.dist_eq] using hp prime

theorem open_mass (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {g : G → E} (hg : Continuous g) {W : Set (E×ℝ)} (ho : IsOpen W) :
    0<(law hg F : Measure (E×ℝ)) W ↔ ∃ (x : G) (y : ℝ),(g x,y)∈W := by
  change 0<(Measure.map (image g) (graph F : Measure (G×ℝ))) W ↔ _
  rw [Measure.map_apply (continuous_image hg).measurable ho.measurableSet]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hp⟩ := nonempty_of_measure_ne_zero h.ne'
    exact ⟨x,y,hp⟩
  · rintro ⟨x,y,hxy⟩
    exact ThetaResidualHaarGraph.full_support hAP hF (ho.preimage (continuous_image hg)) ⟨(x,y),hxy⟩

theorem support (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {g : G → E} (hg : Continuous g) : (law hg F : Measure (E×ℝ)).support=range g ×ˢ univ := by
  rw [Measure.support_eq_forall_isOpen]
  ext z
  change (∀ W : Set (E×ℝ),z∈W → IsOpen W → 0<(law hg F : Measure (E×ℝ)) W) ↔ z.1∈range g ∧ z.2∈univ
  constructor
  · intro h
    refine ⟨?_,mem_univ _⟩
    by_contra hz
    have H := h ((range g)ᶜ ×ˢ univ) ⟨hz,mem_univ _⟩ ((isCompact_range hg).isClosed.isOpen_compl.prod isOpen_univ)
    obtain ⟨x,y,hxy⟩ := (open_mass hAP hF hg ((isCompact_range hg).isClosed.isOpen_compl.prod isOpen_univ)).mp H
    exact hxy.1 ⟨x,rfl⟩
  · rintro ⟨⟨x,hx⟩,_⟩ W hz ho
    exact (open_mass hAP hF hg ho).mpr ⟨x,z.2,by simpa [hx] using hz⟩

#print axioms limit
#print axioms open_mass
#print axioms support
end Arxiv.«2501.03234».ThetaContinuousPrimeObservables
