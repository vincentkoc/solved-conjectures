import Green53GaussianWedgeLaw

/-! # Independent Gaussian planes indexed by the coordinate charts -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Set MeasureTheory ProbabilityTheory Matrix
open scoped Classical ENNReal MatrixOrder
variable {I:Type*} [Fintype I]

noncomputable def planes (I:Type*) [Fintype I] : Measure (I→ℝ×ℝ) :=
  Measure.pi (fun _ : I=>(gaussianReal 0 1).prod (gaussianReal 0 1))

def flatten (x:I→ℝ×ℝ) (k:I×Bool) : ℝ := if k.2 then (x k.1).2 else (x k.1).1

theorem flatten_measurable : Measurable (flatten (I:=I)) := by
  apply measurable_pi_lambda
  rintro ⟨i,b⟩
  cases b <;> simp only [flatten,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem flatten_map : (planes I).map flatten = Measure.pi (fun _ : I×Bool=>gaussianReal 0 1) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply flatten_measurable (MeasurableSet.univ_pi hs)]
  have eq : flatten ⁻¹' (univ.pi s) = univ.pi (fun i=>s (i,false) ×ˢ s (i,true)) := by
    ext x
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h i
      exact ⟨h (i,false),h (i,true)⟩
    · rintro h ⟨i,b⟩
      cases b
      · exact (h i).1
      · exact (h i).2
  rw [eq,planes,Measure.pi_pi,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  simp [Measure.prod_prod,Fintype.prod_bool,mul_comm]

noncomputable def scaled (s:I×Bool→ℝ) (x:I→ℝ×ℝ) : EuclideanSpace ℝ (I×Bool) :=
  WithLp.toLp 2 (fun k => Real.sqrt (s k) * flatten x k)

theorem normal_model [DecidableEq I] (s:I×Bool→ℝ) (nn:∀ k,0≤s k) :
    multivariateGaussian 0 (diagonal s) = (planes I).map (scaled s) := by
  classical
  have root : CFC.sqrt (diagonal s) = diagonal (fun i=>Real.sqrt (s i)) := by
    apply (CFC.sqrt_eq_iff _ _ (posSemidef_diagonal_iff.mpr nn).nonneg
      (posSemidef_diagonal_iff.mpr (fun i=>Real.sqrt_nonneg (s i))).nonneg).mpr
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i=>Real.mul_self_sqrt (nn i))
  rw [multivariateGaussian,root,←map_pi_eq_stdGaussian,←flatten_map,
    Measure.map_map (by fun_prop) flatten_measurable,
    Measure.map_map (by fun_prop) (by exact (PiLp.continuous_toLp 2 (fun _ : I×Bool=>ℝ)).measurable.comp flatten_measurable)]
  congr 1
  funext x
  apply (WithLp.equiv 2 _).injective
  change WithLp.ofLp (0 + _) = WithLp.ofLp (scaled s x)
  simp [scaled,Function.comp_apply,ofLp_toEuclideanCLM]
  funext k
  exact mulVec_diagonal _ _ _
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.planes
#print axioms Green53DirectionalPairs.flatten
#print axioms Green53DirectionalPairs.flatten_measurable
#print axioms Green53DirectionalPairs.flatten_map
#print axioms Green53DirectionalPairs.scaled
#print axioms Green53DirectionalPairs.normal_model
