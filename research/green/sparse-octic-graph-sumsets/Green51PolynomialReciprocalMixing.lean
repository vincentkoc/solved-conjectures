import Green51BooleanCubeDegree
import Green51ReciprocalPhaseCancellation

/-! # Comparison of reciprocal trace observations with an independent linear observation -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical Topology BigOperators

namespace Green51TwistedGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def diagonal (c : K) (f : K → F) : ℝ :=
  ((∑ x : K,additive (c*x⁻¹)*sign (f x):ℤ):ℝ)/(Fintype.card K:ℝ)

noncomputable def independent (c : K) (f : K → F) : ℝ :=
  ((∑ x : K,∑ y : K,additive (c*y)*sign (f x):ℤ):ℝ)/(Fintype.card K:ℝ)^2

theorem independent_average (c : K) (f : K → F) :
    independent c f=if c=0 then diagonal 0 f else 0 := by
  classical
  unfold independent diagonal
  simp_rw [←sum_mul,orthogonal]
  by_cases hc : c=0
  · simp only [if_pos hc,zero_mul,additive,map_zero,sign_zero,one_mul,←mul_sum]
    push_cast
    have nz : (Fintype.card K:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [nz] <;> ring
  · simp [hc]

theorem mixed_average (d : ℕ) (K : ℕ → Type*) [∀ n, Field (K n)]
    [∀ n, CharP (K n) 2] [∀ n, Algebra F (K n)] [∀ n, Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (c : ∀ n,K n) (f : ∀ n,K n → F) (degrees : ∀ n,Degree d (f n)) :
    Tendsto (fun n => diagonal (c n) (f n)-independent (c n) (f n)) atTop (𝓝 0) := by
  classical
  let b : ∀ n,K n := fun n => if c n=0 then 1 else c n
  have nz (n : ℕ) : b n≠0 := by by_cases h : c n=0 <;> simp [b,h]
  have small := uniform_phase_cancellation d K grow b nz (fun n x => sign (f n x))
    (fun n => boolean_flat d _ (degrees n))
  change Tendsto (fun n => diagonal (b n) (f n)) atTop (𝓝 0) at small
  rw [Metric.tendsto_nhds] at small ⊢
  intro ε pos
  filter_upwards [small ε pos] with n hn
  rw [independent_average]
  by_cases h : c n=0
  · simp [h,pos]
  · simpa only [if_neg h,sub_zero,b] using hn

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.independent_average
#print axioms Green51TwistedGraphs.mixed_average
