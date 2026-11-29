import Green53PlanarProductCoordinates

/-! # Gaussian lines have zero mass, including axial directions -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem line_null {a b:ℝ} (nz:a≠0 ∨ b≠0) :
    (gaussianReal 0 1).prod (gaussianReal 0 1) {z:ℝ×ℝ | a*z.1=b*z.2}=0 := by
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  by_cases zero:b=0
  · have az : a≠0 := nz.resolve_right (not_not_intro zero)
    have eq : {z:ℝ×ℝ | a*z.1=b*z.2} = ({0}:Set ℝ) ×ˢ univ := by
      ext z
      simp [zero,az]
    rw [eq,Measure.prod_prod,measure_singleton,zero_mul]
  · have meas : MeasurableSet {z:ℝ×ℝ | a*z.1=b*z.2} :=
      (isClosed_eq (continuous_const.mul continuous_fst) (continuous_const.mul continuous_snd)).measurableSet
    rw [Measure.prod_apply meas]
    have eq (x:ℝ) : (fun y:ℝ=>(x,y)) ⁻¹' {z:ℝ×ℝ | a*z.1=b*z.2} = {a*x/b} := by
      ext y
      change a*x=b*y ↔ y=a*x/b
      rw [eq_div_iff zero,mul_comm y b,eq_comm]
    simp_rw [eq,measure_singleton,lintegral_zero]

theorem edge_null {u:ℝ} (lo:0≤u) (hi:u≤1) :
    (gaussianReal 0 1).prod (gaussianReal 0 1)
      {z:ℝ×ℝ | |Real.sqrt u*z.2| = Real.sqrt (1-u)*z.1}=0 := by
  have nz : Real.sqrt (1-u)≠0 ∨ Real.sqrt u≠0 := by
    by_cases h:u=0
    · left; simp [h]
    · right; exact (Real.sqrt_pos.mpr (lt_of_le_of_ne lo (Ne.symm h))).ne'
  let a := Real.sqrt (1-u)
  let b := Real.sqrt u
  apply measure_mono_null (t:={z:ℝ×ℝ | a*z.1=b*z.2}∪{z:ℝ×ℝ | a*z.1=(-b)*z.2})
  · intro z hz
    change |b*z.2|=a*z.1 at hz
    by_cases h:0≤b*z.2
    · exact Or.inl ((abs_of_nonneg h).symm.trans hz).symm
    · right; change a*z.1=(-b)*z.2; rw [neg_mul,←abs_of_neg (lt_of_not_ge h),hz]
  · exact (measure_union_null (line_null nz) (line_null (by simpa only [neg_ne_zero] using nz)))
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.line_null
#print axioms Green53DirectionalPairs.edge_null
