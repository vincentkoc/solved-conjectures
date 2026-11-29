import Erdos478SummableReturnSpectrum

/-! Deterministic envelopes and finite simultaneous saturation for the canonical deficit. -/
namespace Erdos478.ReturnSpectrum
open Finset Filter Topology SplittingDensity
open scoped Classical
noncomputable section

def capacity (w : ℕ → ℝ) (k : ℕ) : ℝ := if 2≤k then w k*k else 0

theorem weight_le_capacity {p : ℕ} (hp : p.Prime) (w : ℕ → ℝ) (pos : ∀ k,0≤w k) (k : ℕ) :
    w k*coeff k p≤capacity w k := by
  by_cases hk : 2≤k
  · rw [capacity,if_pos hk]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (coefficient_le hp)) (pos k)
  · simp [capacity,hk,low_coeff hp (by omega : k<2)]

theorem full_capacity {p : ℕ} (hp : p.Prime) (w : ℕ → ℝ) (pos : ∀ k,0≤w k)
    (finite : Summable (capacity w)) : weightedDeficit w p≤∑' k,capacity w k := by
  apply (sum_le_sum (s:=range p) (fun k _ => weight_le_capacity hp w pos k)).trans
  apply finite.sum_le_tsum
  intro k _
  unfold capacity
  split
  · exact mul_nonneg (pos k) (Nat.cast_nonneg _)
  · exact le_rfl

theorem prefix_saturated {p K : ℕ} (hp : p.Prime) (cut : (K+2)^(K^2)<p)
    (saturated : ∀ k∈Ico 2 (K+1), (endpoints k p).card=k) (w : ℕ → ℝ) (pos : ∀ k,0≤w k) :
    ∑ k∈Ico 2 (K+1),w k*k≤weightedDeficit w p := by
  have size : K<p := by
    by_cases h : K=0
    · simpa [h] using hp.pos
    have e : 1≤K^2 := Nat.one_le_pow _ _ (by omega)
    have hle : K+2≤(K+2)^(K^2) := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<K+2) e
    omega
  have inside : Ico 2 (K+1) ⊆ range p := fun k hk => mem_range.mpr (by
    have top := (mem_Ico.mp hk).2
    omega)
  have coeffs (k) (hk : k∈Ico 2 (K+1)) : coeff k p=k := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    have small : k≤K := by omega
    have width := (Nat.pow_le_pow_left (show k+2≤K+2 by omega) (k^2)).trans
      (Nat.pow_le_pow_right (by omega : 0<K+2) (Nat.pow_le_pow_left small 2))
    rw [coeff,fixed_gap_layer hp (by omega) (width.trans_lt cut),saturated k hk]
  unfold weightedDeficit
  rw [←sum_congr rfl (fun k hk => congrArg (fun x : ℝ => w k*x) (coeffs k hk))]
  exact sum_le_sum_of_subset_of_nonneg inside (fun k _ _ => mul_nonneg (pos k) (Nat.cast_nonneg _))

#print axioms capacity
#print axioms weight_le_capacity
#print axioms full_capacity
#print axioms prefix_saturated
end
end Erdos478.ReturnSpectrum
