import Green53GaussianFrameReadings
import Green53DisjointFrameVariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Joint weak convergence of signed Hamming readings for disjoint parity rows -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Filter Topology MeasureTheory ProbabilityTheory Green53SparseFrameReadings
open scoped Classical RealInnerProductSpace
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def jointValue (b : I → V J ≃ₗ[F] V J) (c : I → V J) (h : ℝ) (x : V J) :
    EuclideanSpace ℝ I := WithLp.toLp 2 fun i => ((Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ))/h

noncomputable def jointLaw (b : I → V J ≃ₗ[F] V J) (c : I → V J) (h : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ I) :=
  let μ := (PMF.uniformOfFintype (V J)).map (jointValue b c h)
  ⟨μ.toMeasure,inferInstance⟩

theorem joint_projection (b : I → V J ≃ₗ[F] V J) (c : I → V J) (h : ℝ)
    (t : EuclideanSpace ℝ I) :
    charFun (jointLaw b c h) t = charFun (distanceLaw b c (fun i => t i) h) (1:ℝ) := by
  classical
  let μ := PMF.uniformOfFintype (V J)
  let f := jointValue b c h
  let g := fun x : V J => (∑ i,t i*((Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ)))/h
  have fm : Measurable f := measurable_of_countable _
  have gm : Measurable g := measurable_of_countable _
  change charFun (μ.map f).toMeasure t = charFun (μ.map g).toMeasure (1:ℝ)
  rw [←PMF.toMeasure_map f μ fm,←PMF.toMeasure_map g μ gm,charFun_apply,charFun_apply_real,
    integral_map fm.aemeasurable (by fun_prop),integral_map gm.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  have point : inner ℝ (f x) t=g x := by
    rw [PiLp.inner_apply]
    simp only [g,sum_div]
    apply sum_congr rfl
    intro i _
    change inner ℝ (((Fintype.card J:ℝ)-2*(hammingDist (b i x) (c i):ℝ))/h) (t i)=_
    rw [Real.inner_apply]
    ring
  simp [point]

theorem joint_standard (b : (n:ℕ) → I → V (Fin n) ≃ₗ[F] V (Fin n))
    (c : (n:ℕ) → I → V (Fin n)) (D : ℕ → ℕ)
    (sparse : Tendsto (fun n : ℕ => (D n:ℝ)/Real.sqrt n) atTop (𝓝 0))
    (incidence : ∀ᶠ n in atTop, ∀ j:Fin n,
      (univ.filter (fun e:I×Fin n => b n e.1 (Pi.single j 1) e.2 ≠ 0)).card≤D n)
    (apart : ∀ᶠ n in atTop, Function.Injective (fun e:I×Fin n => row (b n e.1) e.2)) :
    Tendsto (fun n => jointLaw (b n) (c n) (Real.sqrt n)) atTop
      (𝓝 (⟨stdGaussian (EuclideanSpace ℝ I),inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ I))) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let v : NNReal := ⟨∑ i,(t i)^2,sum_nonneg fun _ _ => sq_nonneg _⟩
  have variance : Tendsto (fun n => ∑ r∈rows (b n),(theta (b n) (c n) (fun i => t i) r/Real.sqrt n)^2)
      atTop (𝓝 (v:ℝ)) := by
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [apart,eventually_gt_atTop 0] with n sep np
    change (∑ i,(t i)^2)=_
    simpa only [Fintype.card_fin] using (normalized_variance (b n) (c n) (fun i => t i) sep (by simpa using np)).symm
  have growth : Tendsto (fun n:ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have sc := distance_gaussian b c (fun i => t i) D (fun n => Real.sqrt n) growth sparse
    (Eventually.of_forall fun n => by simp [Real.sq_sqrt (Nat.cast_nonneg n)]) (by
      filter_upwards [incidence] with n hn j
      convert hn j using 1 <;> congr! 12 <;> first | rfl | exact Subsingleton.elim _ _) v variance
  have char := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp sc) (1:ℝ)
  simp_rw [joint_projection]
  change Tendsto _ _ (𝓝 (charFun (stdGaussian (EuclideanSpace ℝ I)) t))
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 v) (1:ℝ))) at char
  rw [charFun_stdGaussian]
  rw [charFun_gaussianReal] at char
  have vv : (v:ℝ)=‖t‖^2 := by
    change (∑ i,(t i)^2)=_
    exact (EuclideanSpace.real_norm_sq_eq t).symm
  rw [vv] at char
  convert char using 2 <;> simp <;> push_cast <;> ring
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.jointValue
#print axioms Green53WalshSyndromeCounts.jointLaw
#print axioms Green53WalshSyndromeCounts.joint_projection
#print axioms Green53WalshSyndromeCounts.joint_standard
