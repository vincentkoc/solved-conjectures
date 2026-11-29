import Green53PolarWedgeMass
import Green53GaussianOrthants

/-! # Planar standard Gaussian wedge probability -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def planarDensity (v:ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2*π))⁻¹^2 * exp (-v/2))

theorem planar_mass {a:ℝ} (lo:0≤a) (hi:a≤π/2) :
    (gaussianReal 0 1).prod (gaussianReal 0 1) (wedge a) =
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r*planarDensity (r^2))*ENNReal.ofReal (π-2*a) := by
  have radial (z:ℝ×ℝ) : gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2 =
      planarDensity (z.1^2+z.2^2) := by
    change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z.1)]
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    congr 1
    rw [show -(z.1^2+z.2^2)/2 = -(z.1^2)/2+ -(z.2^2)/2 by ring,Real.exp_add]
    ring
  rw [gaussianReal_of_var_ne_zero _ (one_ne_zero : (1:ℝ≥0)≠0),
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    withDensity_apply _ (wedge_open a).measurableSet]
  simp_rw [radial]
  rw [←lintegral_indicator (wedge_open a).measurableSet]
  exact radial_wedge _ (by unfold planarDensity; fun_prop) lo hi

theorem gaussian_wedge {a:ℝ} (lo:0≤a) (hi:a≤π/2) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1) (wedge a)).toReal =
      1/2-a/π := by
  let μ := gaussianReal 0 1
  have wedge0 : wedge 0 = Ioi (0:ℝ) ×ˢ (univ:Set ℝ) := by ext z; simp [wedge]
  have symm : μ.map (fun x:ℝ=> -x)=μ := by simp [μ,gaussianReal_map_neg]
  have eq := congrArg (fun ν:Measure ℝ=>ν (Iio 0)) symm
  rw [Measure.map_apply measurable_neg measurableSet_Iio] at eq
  have same : μ (Ioi 0)=μ (Iio 0) := by simpa using eq
  have half : (μ.prod μ (wedge 0)).toReal = 1/2 := by
    rw [wedge0,Measure.prod_prod,measure_univ,mul_one,same]
    exact Green53WalshSyndromeCounts.half_line
  change ((gaussianReal 0 1).prod (gaussianReal 0 1) (wedge 0)).toReal=1/2 at half
  rw [planar_mass (a:=0) le_rfl (by positivity),ENNReal.toReal_mul] at half
  simp only [mul_zero,sub_zero,ENNReal.toReal_ofReal pi_pos.le] at half
  rw [planar_mass lo hi, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  field_simp [pi_ne_zero] at half ⊢
  nlinarith [congrArg (fun x:ℝ=>x*(π-2*a)) half]
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.planarDensity
#print axioms Green53DirectionalPairs.planar_mass
#print axioms Green53DirectionalPairs.gaussian_wedge
