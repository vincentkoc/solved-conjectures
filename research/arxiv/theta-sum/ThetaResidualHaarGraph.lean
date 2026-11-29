import ThetaPrimeUnitNeighborhoods
import ThetaAtomlessClassLaws

/-! The measurable graph of the original prime residual has full Haar support over every unit. -/
noncomputable section
open Filter Topology Set MeasureTheory ProbabilityTheory
namespace Arxiv.«2501.03234».ThetaResidualHaarGraph
open ThetaProfiniteUnits ThetaConditionalHaar ThetaPrimeUnitNeighborhoods ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaShortConditionalLaw

def graph (F : G →₁[haar] ℝ) : ProbabilityMeasure (G × ℝ) :=
  ProbabilityMeasure.map (Ω':=G × ℝ) (⟨haar,inferInstance⟩ : ProbabilityMeasure G)
    (f:=fun x : G => (x,F x)) (measurable_id.prodMk (Lp.stronglyMeasurable F).measurable).aemeasurable

lemma rectangle (F : G →₁[haar] ℝ) {q r : ℕ} (hc : haar (fibre q r)≠0) {E : Set ℝ} (hm : MeasurableSet E) :
    (graph F : Measure (G×ℝ)).real (fibre q r ×ˢ E)=haar.real (fibre q r)*(law F hc : Measure ℝ).real E := by
  have hF := (Lp.stronglyMeasurable F).measurable
  have m := ThetaConditionalHaar.measurable q r
  change (Measure.map (fun x => (x,F x)) haar).real _=haar.real _*(Measure.map (fun x => F x) (cond haar (fibre q r))).real _
  have hP : Measurable (fun x : G => (x,F x)) := measurable_id.prodMk hF
  rw [measureReal_def,Measure.map_apply hP (m.prod hm),measureReal_def,measureReal_def,
    Measure.map_apply hF hm,cond_apply m,ENNReal.toReal_mul,ENNReal.toReal_inv]
  have nz : (haar (fibre q r)).toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨hc,measure_ne_top _ _⟩
  rw [← mul_assoc,mul_inv_cancel₀ nz,one_mul]
  congr 2

theorem ball (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {U : Set G} (ho : IsOpen U) (hn : U.Nonempty) (y : ℝ) {d : ℝ} (hd : 0<d) :
    0<(graph F : Measure (G×ℝ)) (U ×ˢ Metric.ball y d) := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨n,hs⟩ := basis ho hx
  have hq := Nat.factorial_pos n
  have hc := positive hAP hq (below x n) (coprime x n)
  have hpos := ThetaClassResidualLaws.full_support hAP hq (below x n) (coprime x n) hF y hd
  have H := rectangle F hc (Metric.isOpen_ball (x:=y) (ε:=d)).measurableSet
  have P : 0<(graph F : Measure (G×ℝ)).real (fibre n.factorial (address x n) ×ˢ Metric.ball y d) := by
    rw [H]
    exact mul_pos (ENNReal.toReal_pos hc (measure_ne_top _ _)) (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _))
  exact (ENNReal.toReal_pos_iff.mp P).1.trans_le (measure_mono (Set.prod_mono hs (Subset.rfl)))

theorem full_support (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {W : Set (G × ℝ)} (ho : IsOpen W) (hn : W.Nonempty) : 0<(graph F : Measure (G × ℝ)) W := by
  obtain ⟨⟨x,y⟩,hw⟩ := hn
  obtain ⟨U,V,uo,vo,ux,vy,hsub⟩ := isOpen_prod_iff.mp ho x y hw
  obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp vo y vy
  exact (ball hAP hF uo ⟨_,ux⟩ y hd).trans_le (measure_mono ((Set.prod_mono (Subset.rfl) hs).trans hsub))

#print axioms rectangle
#print axioms ball
#print axioms full_support
end Arxiv.«2501.03234».ThetaResidualHaarGraph
