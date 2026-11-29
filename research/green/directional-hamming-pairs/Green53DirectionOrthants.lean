import Green53GaussianLineMass
import Green53MedianPairScores

/-! # Probability and null frontier of the paired Hamming cone -/

open scoped Pointwise

namespace Green53DirectionalPairs
open Set Finset MeasureTheory ProbabilityTheory Matrix
open scoped Classical ENNReal
variable {I:Type*} [Fintype I] [DecidableEq I]

def groupMass (u:I→ℝ) (k:I×Bool) : ℝ := if k.2 then u k.1 else 1-u k.1

noncomputable def directionFactor (u:ℝ) : ℝ := 1/2-Real.arcsin (Real.sqrt u)/Real.pi

theorem cone_mass (u:I→ℝ) (lo:∀ i,0≤u i) (hi:∀ i,u i≤1) :
    (multivariateGaussian 0 (diagonal (groupMass u)) (cone I)).toReal=∏ i,directionFactor (u i) := by
  classical
  have nn (k:I×Bool) : 0≤groupMass u k := by rcases k with ⟨i,k⟩; cases k <;> simp [groupMass,lo,hi,sub_nonneg]
  rw [normal_model _ nn,Measure.map_apply (by
    apply (PiLp.continuous_toLp 2 (fun _ : I×Bool=>ℝ)).measurable.comp
    apply measurable_pi_lambda
    intro k
    exact measurable_const.mul ((measurable_pi_apply k).comp flatten_measurable)) (cone_open (I:=I)).measurableSet]
  have pre : scaled (groupMass u) ⁻¹' cone I = Set.univ.pi (fun i=>wedge (Real.arcsin (Real.sqrt (u i)))) := by
    ext x
    simp only [Set.mem_preimage,mem_univ_pi]
    apply forall_congr'
    intro i
    obtain ⟨_,_,hc,hs⟩ := unit_coefficients (lo i) (hi i)
    change |Real.sqrt (u i)*(x i).2| < Real.sqrt (1-u i)*(x i).1 ↔
      |(x i).2| *Real.sin _ < (x i).1*Real.cos _
    rw [hs,hc,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm _ |(x i).2|,mul_comm _ (x i).1]
  rw [pre,planes,Measure.pi_pi,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  obtain ⟨l,h,_,_⟩ := unit_coefficients (lo i) (hi i)
  exact gaussian_wedge l h

theorem cone_frontier (u:I→ℝ) (lo:∀ i,0≤u i) (hi:∀ i,u i≤1) :
    multivariateGaussian 0 (diagonal (groupMass u)) (frontier (cone I))=0 := by
  classical
  have nn (k:I×Bool) : 0≤groupMass u k := by rcases k with ⟨i,k⟩; cases k <;> simp [groupMass,lo,hi,sub_nonneg]
  rw [normal_model _ nn,Measure.map_apply (by
    apply (PiLp.continuous_toLp 2 (fun _ : I×Bool=>ℝ)).measurable.comp
    apply measurable_pi_lambda
    intro k
    exact measurable_const.mul ((measurable_pi_apply k).comp flatten_measurable)) isClosed_frontier.measurableSet]
  let E (i:I) := {z:ℝ×ℝ | |Real.sqrt (u i)*z.2|=Real.sqrt (1-u i)*z.1}
  have zero (i:I) : planes I ((fun x:I→ℝ×ℝ=>x i) ⁻¹' E i)=0 := by
    have mE : MeasurableSet (E i) := (isClosed_eq (continuous_const.mul continuous_snd).abs
      (continuous_const.mul continuous_fst)).measurableSet
    rw [planes,(measurePreserving_eval (fun _ : I=>(gaussianReal 0 1).prod (gaussianReal 0 1)) i).measure_preimage mE.nullMeasurableSet]
    exact edge_null (lo i) (hi i)
  apply measure_mono_null (t:=⋃ i,(fun x:I→ℝ×ℝ=>x i) ⁻¹' E i) _ (measure_iUnion_null zero)
  intro x hx
  let v:=scaled (groupMass u) x
  change v∈frontier (cone I) at hx
  have outside : ¬∀ i,|v (i,true)|<v (i,false) := by
    intro inside
    exact hx.2 ((cone_open (I:=I)).interior_eq.symm ▸ inside)
  obtain ⟨i,fail⟩ := not_forall.mp outside
  have closed : IsClosed {v:EuclideanSpace ℝ (I×Bool) | |v (i,true)|≤v (i,false)} :=
    isClosed_le (PiLp.continuous_apply _ _ _).abs (PiLp.continuous_apply _ _ _)
  have le := closure_minimal (t:={v:EuclideanSpace ℝ (I×Bool) | |v (i,true)|≤v (i,false)})
    (fun z (hz:z∈cone I)=>(hz i).le) closed hx.1
  exact mem_iUnion.mpr ⟨i,le_antisymm le (le_of_not_gt fail)⟩
end Green53DirectionalPairs

#print axioms Green53DirectionalPairs.groupMass
#print axioms Green53DirectionalPairs.directionFactor
#print axioms Green53DirectionalPairs.cone_mass
#print axioms Green53DirectionalPairs.cone_frontier
