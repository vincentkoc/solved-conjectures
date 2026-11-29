import Green53AngularWedge

/-! # Angular mass of a radial density -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Set Real MeasureTheory
open scoped ENNReal

theorem radial_wedge (f:ℝ→ℝ≥0∞) (hf:Measurable f) {a:ℝ} (lo:0≤a) (hi:a≤π/2) :
    (∫⁻ z:ℝ×ℝ, (wedge a).indicator (fun z=>f (z.1^2+z.2^2)) z) =
      (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*f (r^2)) * ENNReal.ofReal (π-2*a) := by
  let J := Ioo (-(π/2-a)) (π/2-a)
  let g : ℝ→ℝ≥0∞ := J.indicator (fun _ => 1)
  have hJ : MeasurableSet J := measurableSet_Ioo
  have hg : Measurable g := measurable_const.indicator hJ
  have sub : J ⊆ Ioo (-π) π := by
    intro x hx
    obtain ⟨hl,hr⟩ := hx
    constructor <;> linarith [pi_pos]
  have angular : (∫⁻ t in Ioo (-π) π, g t) = ENNReal.ofReal (π-2*a) := by
    rw [show g=J.indicator (fun _=>1) from rfl,lintegral_indicator hJ,
      Measure.restrict_restrict hJ,inter_eq_left.mpr sub]
    simp [J,Real.volume_Ioo]
    congr 1 <;> ring
  rw [← lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ z:ℝ×ℝ in (Ioi 0 ×ˢ Ioo (-π) π),
        (ENNReal.ofReal z.1*f (z.1^2))*g z.2 := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      rintro ⟨r,t⟩ ⟨hr,hl,hu⟩
      change ENNReal.ofReal r * ((wedge a).indicator _ (r*cos t,r*sin t))=_
      have iff' : (r*cos t,r*sin t)∈wedge a ↔ t∈J :=
        (polar_wedge hr (abs_le.mpr ⟨hl.le,hu.le⟩) lo hi).trans abs_lt
      by_cases h:t∈J
      · rw [indicator_of_mem (iff'.mpr h)]
        simp only [g,indicator_of_mem h,mul_one]
        congr 2
        calc
          (r*cos t)^2 + (r*sin t)^2 = r^2*(sin t^2+cos t^2) := by ring
          _ = r^2 := by rw [sin_sq_add_cos_sq,mul_one]
      · simp [g,indicator_of_notMem h,indicator_of_notMem (fun w=>h (iff'.mp w))]
    _ = _ := by
      change (∫⁻ z:ℝ×ℝ, (ENNReal.ofReal z.1*f (z.1^2))*g z.2
        ∂(volume.prod volume).restrict (Ioi 0 ×ˢ Ioo (-π) π)) = _
      rw [← Measure.prod_restrict]
      exact (lintegral_prod_mul (f:=fun r:ℝ=>ENNReal.ofReal r*f (r^2))
        (g:=g) (by fun_prop) hg.aemeasurable).trans (by rw [angular])
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.radial_wedge
