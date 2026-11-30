import Green85IntervalOptimalCap

/-! # A symmetric diagonal band and its rectangle area cap -/

namespace Green85IntervalDiagonalBand

open Set MeasureTheory Real Green85IntervalOverlap Green85IntervalRectangleCap

def strip (r : ℝ) : Set (ℝ × ℝ) :=
  (Ioo 0 1 ×ˢ Ioo 0 1) ∩ {p | |p.1-p.2| < r}

theorem strip_open (r : ℝ) : IsOpen (strip r) := by
  apply IsOpen.inter (isOpen_Ioo.prod isOpen_Ioo)
  exact isOpen_lt (by fun_prop) continuous_const

theorem strip_box (r : ℝ) : strip r ⊆ unitBox := by
  intro p hp
  exact ⟨Ioo_subset_Icc_self hp.1.1,Ioo_subset_Icc_self hp.1.2⟩

theorem strip_nonempty {r : ℝ} (rp : 0 < r) : (strip r).Nonempty := by
  refine ⟨(1/2,1/2),?_⟩
  change ((_ ∧ _) ∧ _ ∧ _) ∧ |(1/2:ℝ)-1/2| < r
  norm_num [rp]

theorem strip_section {r x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    vertical (strip r) x = Ioo (max 0 (x-r)) (min 1 (x+r)) := by
  ext y
  change ((x ∈ Ioo 0 1 ∧ y ∈ Ioo 0 1) ∧ |x-y| < r) ↔ _
  simp only [hx,true_and,mem_Ioo, max_lt_iff,lt_min_iff,abs_lt]
  constructor <;> intro h <;> constructor <;> constructor <;> linarith

theorem section_empty {r x : ℝ} (hx : x ∉ Ioo (0:ℝ) 1) : vertical (strip r) x = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hy => hx hy.1.1

theorem strip_intervals (r x : ℝ) : (vertical (strip r) x).OrdConnected := by
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · rw [strip_section hx]; infer_instance
  · rw [section_empty hx]; infer_instance

theorem strip_cap {r : ℝ} (rp : 0 ≤ r) : areaCap (strip r) (r^2) := by
  intro u v y z hc
  obtain ⟨a,b,c,d⟩ := (corner_iff ..).mp hc
  have h₁ := abs_lt.mp (show |u-y| < r from a.2)
  have h₂ := abs_lt.mp (show |v-y| < r from b.2)
  have h₃ := abs_lt.mp (show |v-z| < r from c.2)
  have h₄ := abs_lt.mp (show |u-z| < r from d.2)
  change -r < u-y ∧ u-y < r at h₁
  change -r < v-y ∧ v-y < r at h₂
  change -r < v-z ∧ v-z < r at h₃
  change -r < u-z ∧ u-z < r at h₄
  have diam : |u-v| + |y-z| ≤ 2*r := by
    rw [abs_eq_max_neg,abs_eq_max_neg]
    grind
  nlinarith [sq_nonneg (|u-v| - |y-z|),mul_nonneg (sub_nonneg.mpr diam)
    (by positivity : 0 ≤ 2*r+(|u-v| + |y-z|))]

end Green85IntervalDiagonalBand

#print axioms Green85IntervalDiagonalBand.strip
#print axioms Green85IntervalDiagonalBand.strip_open
#print axioms Green85IntervalDiagonalBand.strip_box
#print axioms Green85IntervalDiagonalBand.strip_nonempty
#print axioms Green85IntervalDiagonalBand.strip_section
#print axioms Green85IntervalDiagonalBand.section_empty
#print axioms Green85IntervalDiagonalBand.strip_intervals
#print axioms Green85IntervalDiagonalBand.strip_cap
