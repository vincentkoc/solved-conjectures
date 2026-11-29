import Green53TypicalDenseLabels
import Green53SparseParitySections
import Green53HistogramDecay
import Green53MedianThresholdDimensions

/-! # Bounds on the actual maximum affine dimension one radius above the median -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

noncomputable def radius_dimension {K n : ℕ} (b : Fin K→Frame n) (c : Fin K→Cube n) (R : ℕ)
    (T : Finset (Cube n)) := maxCosetDim F (Cube n) (erased_uncovered b c R T+erased_uncovered b c R T)

def two_dimensions {k n : ℕ} (b : Fin (k+1)→Frame n) : Prop :=
  n%2=1 → ∀ (c : Fin (k+1)→Cube n) (T : Finset (Cube n)), 2*T.card<2^(n/4) →
    let dim := radius_dimension b c ((n+1)/2) T
    n-(k+2)≤ dim ∧ dim≤n-(k+1)

theorem upper_fraction (k n : ℕ) :
    fail_share (k+1) n (fun b => majority_columns b k)≤(4*2^(2^k):ℝ)^(k+1)*(1/2:ℝ)^n := by
  have h := dense_tuple_rate (k+1) n k
  have phase : (2:ℝ)^k*(1/2)^(k+1)=1/2 := by rw [pow_succ,div_pow,one_pow]; field_simp
  rw [phase] at h
  unfold fail_share
  have pos : (0:ℝ)<Fintype.card (Fin (k+1)→Frame n) := by exact_mod_cast Fintype.card_pos
  exact (div_le_iff₀ pos).mpr (h.trans_eq (by ring))

theorem parity_fraction {k n : ℕ} (three : 2≤k) (pos : 0<n) :
    fail_share (k+1) n sparse_section ≤
      ((k+1:ℝ)*4^k*2^k*2^(k+1))*((1+1/(2:ℝ)^k)^(k+1)/2)^(n/(k+1)) := by
  rw [failure_mass]
  have h := sparse_section_tail (k:=k) pos
  have d := mul_le_mul_of_nonneg_left (histogram_decay three n)
    (show (0:ℝ)≤(k+1:ℝ)*4^k*2^k by positivity)
  exact h.trans (by simpa only [mul_div_assoc,mul_assoc] using d)

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.radius_dimension
#print axioms Green53ThreeZeroHammingWindow.two_dimensions
#print axioms Green53ThreeZeroHammingWindow.upper_fraction
#print axioms Green53ThreeZeroHammingWindow.parity_fraction
