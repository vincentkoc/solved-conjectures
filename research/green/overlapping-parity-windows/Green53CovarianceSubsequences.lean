import Green53CorrelatedFrameGaussian
import Green53GaussianCentralMass
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Positive limiting lower frequency in any neighbourhood of the origin -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Green53WalshSyndromeCounts
open scoped Classical ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ → Type*} [∀ n,Fintype (J n)]

theorem normalized_entry_bound {R : Type*} (A:Finset R) (w:I → R → ℝ) (h K C:ℝ)
    (hp:0<h) (size:(A.card:ℝ)≤K*h^2) (bound:∀ i,∀ r∈A, |w i r|≤C/h) (i j:I) :
    |gram_entry A w i j| ≤ K*C^2 := by
  apply (gram_bound A w (C/h) bound i j).trans
  calc
    _ ≤ (K*h^2)*(C/h)^2 := mul_le_mul_of_nonneg_right size (sq_nonneg _)
    _ = _ := by field_simp <;> ring

theorem lower_near_zero (A : (n:ℕ) → Finset (V (J n))) (w : (n:ℕ) → I → V (J n) → ℝ)
    (D : ℕ → ℕ) (h : ℕ → ℝ) {K C : ℝ} (cn : 0≤C)
    (growth : Tendsto h atTop atTop) (sparse : Tendsto (fun n => (D n:ℝ)/h n) atTop (𝓝 0))
    (size : ∀ᶠ n in atTop, ((A n).card:ℝ)≤K*(h n)^2)
    (width : ∀ᶠ n in atTop, ∀ i,∀ r∈A n, |w n i r|≤C/h n)
    (structure_ok : ∀ᶠ n in atTop, 0∉A n ∧ ∀ j,(active (A n) j).card≤D n)
    (U : Set (EuclideanSpace ℝ I)) (op:IsOpen U) (contains:(0:EuclideanSpace ℝ I)∈U) :
    0 < liminf (fun n => ((vectorLaw (A n) (w n) : ProbabilityMeasure _) : Measure _) U) atTop := by
  let read := fun n => ((vectorLaw (A n) (w n) : ProbabilityMeasure _) : Measure _) U
  obtain ⟨f,fl,ft⟩ := exists_seq_tendsto_liminf (u:=read) (f:=atTop)
  let M (n:ℕ) := gram_entry (A (f n)) (w (f n))
  have bounds : ∀ᶠ n in atTop,∀ i j,|M n i j|≤K*C^2 := by
    have all : ∀ᶠ m in atTop, ∀ i j,|gram_entry (A m) (w m) i j|≤K*C^2 := by
      filter_upwards [growth.eventually_gt_atTop 0,size,width] with m hm sz bd
      exact normalized_entry_bound (A m) (w m) (h m) K C hm sz bd
    exact ft.eventually all
  obtain ⟨S,g,hg,entries⟩ := bounded_subsequence M (K*C^2) bounds
  let k := f ∘ g
  have kt : Tendsto k atTop atTop := ft.comp hg.tendsto_atTop
  have lawLim := vector_gaussian (fun n => A (k n)) (fun n => w (k n)) (D ∘ k) (h ∘ k) cn
    (growth.comp kt) (sparse.comp kt) (kt.eventually size) (kt.eventually width) (kt.eventually structure_ok) S entries
  have mass := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lawLim op
  have last : Tendsto (read ∘ k) atTop (𝓝 (liminf read atTop)) := fl.comp hg.tendsto_atTop
  change multivariateGaussian 0 S U ≤ liminf (read ∘ k) atTop at mass
  rw [last.liminf_eq] at mass
  exact (central_positive S U op contains).trans_le mass
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.normalized_entry_bound
#print axioms Green53CorrelatedReadings.lower_near_zero
