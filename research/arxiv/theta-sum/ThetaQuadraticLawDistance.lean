import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A quadratic error bound on a common probability space controls the Lévy–Prokhorov distance. -/
namespace Arxiv.«2501.03234».ThetaQuadraticLawDistance
open Filter Topology Set Metric MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f g : Ω → ℝ}

theorem one_side (mf : Measurable f) (mg : Measurable g) (I : Integrable (fun x => (f x-g x)^2) P)
    {E : Set ℝ} (hE : MeasurableSet E) {r : ℝ} (hr : 0 < r) :
    (P.map f).real E ≤ (P.map g).real (thickening r E)+(∫ x,(f x-g x)^2 ∂P)/r^2 := by
  classical
  let A := f ⁻¹' E
  let B := g ⁻¹' thickening r E
  let D := {x | r ≤ |f x-g x|}
  have mD : MeasurableSet D := measurableSet_le measurable_const (continuous_abs.measurable.comp (mf.sub mg))
  have sub : A ⊆ B∪D := by
    intro x hx;by_cases h : x∈D
    · exact Or.inr h
    · apply Or.inl
      apply (mem_thickening_iff_exists_edist_lt E _).mpr
      refine ⟨f x,hx,?_⟩
      rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg,Real.dist_eq,abs_sub_comm]
      exact lt_of_not_ge h
  have M := (measureReal_mono (μ:=P) sub).trans (measureReal_union_le B D)
  let d := D.indicator (fun _ => (1:ℝ))
  have id : Integrable d P := (integrable_const (1:ℝ)).indicator mD
  have ub (x : Ω) : r^2*d x ≤ (f x-g x)^2 := by
    by_cases h : x∈D
    · rw [show d x=1 from Set.indicator_of_mem h _,mul_one]
      simpa only [sq_abs] using pow_le_pow_left₀ hr.le (show r ≤ |f x-g x| from h) 2
    · rw [show d x=0 from Set.indicator_of_notMem h _,mul_zero];exact sq_nonneg _
  have T := integral_mono (id.const_mul _) I ub
  rw [integral_const_mul,show (∫ x,d x ∂P)=P.real D from integral_indicator_one mD] at T
  have K := (le_div_iff₀ (sq_pos_of_pos hr)).mpr (show P.real D*r^2 ≤ _ from (mul_comm (P.real D) (r^2)).trans_le T)
  simp only [measureReal_def,Measure.map_apply mf hE,Measure.map_apply mg isOpen_thickening.measurableSet]
  exact M.trans (add_le_add le_rfl K)

theorem close (mf : Measurable f) (mg : Measurable g) (I : Integrable (fun x => (f x-g x)^2) P)
    {r : ℝ} (hr : 0 ≤ r) (cost : (∫ x,(f x-g x)^2 ∂P) ≤ r^3) :
    levyProkhorovDist (P.map f) (P.map g) ≤ r := by
  have swap (x : Ω) : (g x-f x)^2=(f x-g x)^2 := by ring
  have J : Integrable (fun x => (g x-f x)^2) P := by simpa only [swap] using I
  have E := levyProkhorovEDist_le_of_forall (P.map f) (P.map g) (ENNReal.ofReal r)
  have H : levyProkhorovEDist (P.map f) (P.map g) ≤ ENNReal.ofReal r := by
    apply E;intro ε s hs he hm
    have εr : r < ε.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hr he.ne).mp hs
    have pos := hr.trans_lt εr
    have K : (∫ x,(f x-g x)^2 ∂P)/ε.toReal^2 ≤ ε.toReal := by
      apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
      have t := pow_le_pow_left₀ hr εr.le 3
      linarith only [cost,t]
    have a := (one_side mf mg I hm pos).trans (add_le_add le_rfl K)
    have b := one_side mg mf J hm pos
    simp_rw [swap] at b
    have b' := b.trans (add_le_add le_rfl K)
    constructor
    · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,he.ne⟩)).mp
      rw [ENNReal.toReal_add (measure_ne_top _ _) he.ne];exact a
    · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,he.ne⟩)).mp
      rw [ENNReal.toReal_add (measure_ne_top _ _) he.ne];exact b'
  simpa only [levyProkhorovDist,ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H

#print axioms one_side
#print axioms close
end
end Arxiv.«2501.03234».ThetaQuadraticLawDistance
