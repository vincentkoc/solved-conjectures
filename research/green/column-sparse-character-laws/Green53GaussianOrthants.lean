import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Gaussian coordinate thresholds and their null boundary -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
variable {I : Type*} [Fintype I]

def below (a : I → ℝ) : Set (EuclideanSpace ℝ I) := {x | ∀ i, x i < a i}

theorem below_open (a : I → ℝ) : IsOpen (below a) := by
  have eq : below a = ⋂ i, {x : EuclideanSpace ℝ I | x i<a i} := by ext; simp [below]
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (PiLp.continuous_apply 2 (fun _ : I => ℝ) i) continuous_const

theorem below_frontier (a : I → ℝ) : stdGaussian (EuclideanSpace ℝ I) (frontier (below a))=0 := by
  classical
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let μ := stdGaussian (EuclideanSpace ℝ I)
  let S (i:I) := {x : EuclideanSpace ℝ I | x i=a i}
  have slice (i:I) : μ (S i)=0 := by
    change stdGaussian (EuclideanSpace ℝ I) {x : EuclideanSpace ℝ I | x i=a i}=0
    rw [←map_pi_eq_stdGaussian,Measure.map_apply (by exact (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable)
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : I => ℝ) i) continuous_const).measurableSet]
    change Measure.pi (fun _ : I => gaussianReal 0 1) ((fun v:I → ℝ => v i) ⁻¹' ({a i} : Set ℝ))=0
    rw [(measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    exact measure_singleton _
  apply measure_mono_null (t:=⋃ i,S i) _ (measure_iUnion_null slice)
  intro x hx
  have closed (i:I) : IsClosed {y : EuclideanSpace ℝ I | y i≤a i} := isClosed_le (PiLp.continuous_apply 2 (fun _ : I => ℝ) i) continuous_const
  have bound (i:I) : x i≤a i := closure_minimal (fun _ ht => (ht i).le) (closed i) hx.1
  have missing : ¬∀ i,x i<a i := by
    have hn : x ∉ interior (below a) := hx.2
    rw [(below_open a).interior_eq] at hn
    exact hn
  obtain ⟨i,op⟩ := not_forall.mp missing
  exact mem_iUnion.mpr ⟨i,le_antisymm (bound i) (le_of_not_gt op)⟩

theorem below_mass (a : I → ℝ) : stdGaussian (EuclideanSpace ℝ I) (below a)=
    ∏ i,gaussianReal 0 1 (Set.Iio (a i)) := by
  rw [←map_pi_eq_stdGaussian,Measure.map_apply (by fun_prop) (below_open a).measurableSet]
  have eq : WithLp.toLp 2 ⁻¹' below a = Set.univ.pi (fun i => Set.Iio (a i)) := by ext x; simp [below]
  rw [eq,Measure.pi_pi]

theorem half_line : (gaussianReal 0 1 (Set.Iio 0)).toReal=1/2 := by
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let μ := gaussianReal 0 1
  have same : μ (Ioi 0)=μ (Iio 0) := by
    have sym : μ.map (fun x:ℝ => -x)=μ := by simp [μ,gaussianReal_map_neg]
    have eq := congrArg (fun ν:Measure ℝ => ν (Iio 0)) sym
    rw [Measure.map_apply measurable_neg measurableSet_Iio] at eq
    simpa using eq
  have disj : Disjoint (Iio (0:ℝ)) (Ioi 0) := Set.disjoint_left.mpr (by intro x h k; exact (not_lt_of_ge (le_of_lt (show x < 0 from h))) (show 0 < x from k))
  have together : (Iio (0:ℝ)) ∪ (Ioi 0) = ({0}:Set ℝ)ᶜ := by ext x; simp [lt_or_lt_iff_ne]
  have mass : μ (Iio 0)+μ (Iio 0)=1 := by
    calc
      _ = μ (Iio 0)+μ (Ioi 0) := congrArg (fun y => μ (Iio 0)+y) same.symm
      _ = 1 := by rw [←measure_union disj measurableSet_Ioi,together,measure_compl (measurableSet_singleton _) (by finiteness)]; simp [μ]
  have realSum := congrArg ENNReal.toReal mass
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at realSum
  change (μ (Iio 0)).toReal=1/2
  linarith
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.below
#print axioms Green53WalshSyndromeCounts.below_open
#print axioms Green53WalshSyndromeCounts.below_frontier
#print axioms Green53WalshSyndromeCounts.below_mass
#print axioms Green53WalshSyndromeCounts.half_line
