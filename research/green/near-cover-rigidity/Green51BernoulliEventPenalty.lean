import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Bernoulli

/-! # Hoeffding's centered Bernoulli bound for a deficit in event mass -/

open scoped Pointwise

open Real MeasureTheory ProbabilityTheory
namespace Green51NearCoverRigidity

/-- Hoeffding's lemma applied to the two-point law with success probability u. -/
theorem bernoulli_penalty {u s : ℝ} (un : 0≤u) (uu : u≤1) (sp : 0< s) :
    (1+(exp (-s)-1)*u)*exp (s*u)≤exp (s^2/8) := by
  let p : Set.Icc (0:ℝ) 1 := ⟨u,un,uu⟩
  let μ := bernoulliMeasure true false p
  let X := fun b : Bool => if b then u-1 else u
  have B (b : Bool) : X b∈Set.Icc (u-1) u := by cases b <;> simp [X]
  have h := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero
    (μ:=μ) (X:=X) (a:=u-1) (b:=u) (measurable_of_countable _).aemeasurable
    (Filter.Eventually.of_forall B) (by
      change ∫ b,X b ∂(bernoulliMeasure true false p)=0
      rw [integral_bernoulliMeasure]
      simp [X,p,smul_eq_mul];ring) sp
  rw [mgf] at h
  change (∫ b,exp (s*X b) ∂(bernoulliMeasure true false p))≤_ at h
  rw [integral_bernoulliMeasure] at h
  simp only [p,X,if_true,if_false,Bool.false_eq_true,smul_eq_mul,sub_sub_cancel] at h
  rw [show s*(u-1)= -s+s*u by ring,exp_add] at h
  norm_num at h
  rw [show (1/4:ℝ)*s^2/2=s^2/8 by ring] at h
  linarith only [h]

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.bernoulli_penalty
