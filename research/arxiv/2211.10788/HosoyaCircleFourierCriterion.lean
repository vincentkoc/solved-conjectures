import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

/-! A Fourier convergence criterion for probability measures on the circle. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Filter MeasureTheory Set
open scoped Topology

abbrev Torus := AddCircle (1:ℝ)
noncomputable def sampleIntegral (μ : ProbabilityMeasure Torus) : C(Torus,ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x,f x ∂(μ:Measure Torus)
  map_add' f g := by
    change (∫ x,f x+g x ∂(μ:Measure Torus))=_
    apply integral_add <;> exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  map_smul' c f := by simp [integral_const_mul]

theorem integral_distance (μ : ProbabilityMeasure Torus) (f g : C(Torus,ℂ)) :
    dist (sampleIntegral μ f) (sampleIntegral μ g)≤dist f g := by
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  change ‖∫ x,(f-g) x ∂(μ:Measure Torus)‖≤‖f-g‖
  have h := norm_integral_le_of_norm_le_const (μ:=(μ:Measure Torus))
    (Eventually.of_forall fun x => (f-g).norm_coe_le_norm x)
  simpa using h

theorem circle_weak {ι : Type*} {l : Filter ι} (μ : ι → ProbabilityMeasure Torus)
    (ν : ProbabilityMeasure Torus)
    (basis : ∀ n : ℤ, Tendsto (fun i => sampleIntegral (μ i) (fourier n)) l
      (𝓝 (sampleIntegral ν (fourier n)))) : Tendsto μ l (𝓝 ν) := by
  let G : Submodule ℂ C(Torus,ℂ) := {
    carrier := {f | Tendsto (fun i => sampleIntegral (μ i) f) l (𝓝 (sampleIntegral ν f))}
    zero_mem' := by simp;exact tendsto_const_nhds
    add_mem' := by intro f g hf hg; simpa using hf.add hg
    smul_mem' := by intro c f hf; simpa using hf.const_mul c }
  have le : Submodule.span ℂ (Set.range (@fourier (1:ℝ)))≤G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact basis n
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr
  intro test
  let f := test.toContinuousMap
  change Tendsto (fun i => sampleIntegral (μ i) f) l (𝓝 (sampleIntegral ν f))
  have top : f∈(Submodule.span ℂ (Set.range (@fourier (1:ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top];exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨g,hg,near⟩ := Metric.mem_closure_iff.mp top (ε/3) (by positivity)
  have lim : Tendsto (fun i => sampleIntegral (μ i) g) l (𝓝 (sampleIntegral ν g)) := le hg
  filter_upwards [Metric.tendsto_nhds.mp lim (ε/3) (by positivity)] with i hi
  have a := dist_triangle (sampleIntegral (μ i) f) (sampleIntegral (μ i) g) (sampleIntegral ν f)
  have b := dist_triangle (sampleIntegral (μ i) g) (sampleIntegral ν g) (sampleIntegral ν f)
  have aa := integral_distance (μ i) f g
  have bb := integral_distance ν g f
  rw [dist_comm g f] at bb
  linarith

#print axioms circle_weak
end Arxiv.«2211.10788».PrimeRotation
