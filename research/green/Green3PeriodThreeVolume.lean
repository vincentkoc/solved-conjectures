import Green3TruncatedPeriodThree
import Mathlib

/-! # Exact measure and top endpoint of a truncated period-three construction -/

namespace Green3PeriodThreeVolume

open Set Finset MeasureTheory Green3TruncatedPeriodThree

theorem measure {q : ℝ} (hq : 0<q) (one : q<1) (k : ℕ) :
    volume (comb q k)=ENNReal.ofReal (∑ j∈Finset.range k,(q^(3*j+1)-q^(3*j+2))) := by
  classical
  have dis : (Finset.range k : Set ℕ).PairwiseDisjoint (cell q) := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact apart hq one h
    · exact (apart hq one h).symm
  rw [comb,measure_biUnion_finset dis (fun _ _ => measurableSet_Ioo)]
  simp only [cell,Real.volume_Ioo]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro i hi
  exact sub_nonneg.mpr (pow_le_pow_of_le_one hq.le one.le (by omega))

theorem value {q : ℝ} (hq : 0<q) (one : q<1) (k : ℕ) :
    volume (comb q k)=ENNReal.ofReal (q*(1-q^(3*k))/(1+q+q^2)) := by
  rw [measure hq one]
  congr 1
  have split : (∑ j∈Finset.range k,(q^(3*j+1)-q^(3*j+2))) =
      q*(1-q)*∑ j∈Finset.range k,(q^3)^j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add,pow_add,pow_mul]
    ring
  rw [split]
  apply (eq_div_iff (by positivity : (1+q+q^2)≠0)).2
  calc
    _ = q*((1-q^3)*∑ j∈Finset.range k,(q^3)^j) := by ring
    _ = _ := by rw [mul_neg_geom_sum,←pow_mul]

theorem isOpen_comb (q : ℝ) (k : ℕ) : IsOpen (comb q k) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo

theorem bounds {q : ℝ} (hq : 0<q) (one : q<1) (k : ℕ) : comb q k⊆Icc 0 1 := by
  intro x hx
  obtain ⟨j,_,lo,hi⟩ := mem_iUnion₂.mp hx
  exact ⟨(le_of_lt ((pow_pos hq _).trans lo)),hi.le.trans (pow_le_one₀ hq.le one.le)⟩

theorem top {q : ℝ} (hq : 0<q) (one : q<1) {k : ℕ} (hk : 0<k) : IsLUB (comb q k) q := by
  constructor
  · intro x hx
    obtain ⟨j,_,lo,hi⟩ := mem_iUnion₂.mp hx
    exact hi.le.trans (by simpa using pow_le_pow_of_le_one hq.le one.le (show 1≤3*j+1 by omega))
  · intro c hc
    by_contra! less
    have gap : q^2<q := by nlinarith [mul_pos hq (sub_pos.mpr one)]
    obtain ⟨x,hx,hq'⟩ := exists_between (max_lt gap less)
    have mem : x∈comb q k := mem_iUnion₂.mpr ⟨0,mem_range.mpr hk,by
      simpa [cell] using (show x∈Ioo (q^2) q from ⟨lt_of_le_of_lt (le_max_left ..) hx,hq'⟩)⟩
    exact (not_lt_of_ge (hc mem)) (lt_of_le_of_lt (le_max_right ..) hx)

end Green3PeriodThreeVolume

#print axioms Green3PeriodThreeVolume.value
