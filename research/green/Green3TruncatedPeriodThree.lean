import Green3OpenProductIntervals
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Truncations of the period-three product-free construction -/

namespace Green3TruncatedPeriodThree

open Set Finset MeasureTheory Green3OpenProductIntervals

def cell (q : ℝ) (j : ℕ) : Set ℝ := Ioo (q^(3*j+2)) (q^(3*j+1))

def comb (q : ℝ) (k : ℕ) : Set ℝ := ⋃ j∈range k,cell q j

theorem free {q : ℝ} (hq : 0<q) (one : q<1) (k : ℕ) : ProductFree (comb q k) := by
  intro x hx y hy hxy
  obtain ⟨i,_,xi⟩ := mem_iUnion₂.mp hx
  obtain ⟨j,_,yj⟩ := mem_iUnion₂.mp hy
  obtain ⟨t,_,zt⟩ := mem_iUnion₂.mp hxy
  obtain ⟨xl,xh⟩ := xi
  obtain ⟨yl,yh⟩ := yj
  obtain ⟨zl,zh⟩ := zt
  by_cases h : t ≤ i+j
  · have u : x*y<q^(3*i+1)*q^(3*j+1) := (mul_lt_mul_of_pos_right xh ((pow_pos hq _).trans yl)).trans
      (mul_lt_mul_of_pos_left yh (pow_pos hq _))
    rw [←pow_add] at u
    exact (not_lt_of_ge (pow_le_pow_of_le_one hq.le one.le
      (show 3*t+2≤(3*i+1)+(3*j+1) by omega))) (zl.trans u)
  · have lo : q^(3*i+2)*q^(3*j+2)<x*y :=
      (mul_lt_mul_of_pos_right xl (pow_pos hq _)).trans
        (mul_lt_mul_of_pos_left yl ((pow_pos hq _).trans xl))
    rw [←pow_add] at lo
    exact (not_lt_of_ge (pow_le_pow_of_le_one hq.le one.le
      (show (3*i+2)+(3*j+2)≤3*t+1 by omega))) (lo.trans zh)

theorem apart {q : ℝ} (hq : 0<q) (one : q<1) {i j : ℕ} (h : i<j) :
    Disjoint (cell q i) (cell q j) := by
  apply Set.disjoint_left.mpr
  intro x xi xj
  exact (not_lt_of_ge (pow_le_pow_of_le_one hq.le one.le
    (show 3*i+2≤3*j+1 by omega))) (xi.1.trans xj.2)

end Green3TruncatedPeriodThree

#print axioms Green3TruncatedPeriodThree.free
