import Green85IntervalOverlap

/-! # Horizontal slices of the overlap under a rectangle area cap -/

namespace Green85IntervalRectangleCap

open Set MeasureTheory Green85IntervalSliceBounds Green85IntervalOverlap
open scoped ENNReal

def corners (A : Set (ℝ × ℝ)) (u v y z : ℝ) : Prop :=
  {(u,y),(v,y),(v,z),(u,z)} ⊆ A

def areaCap (A : Set (ℝ × ℝ)) (R : ℝ) : Prop :=
  ∀ u v y z : ℝ, corners A u v y z → |u-v| * |y-z| ≤ R

theorem corner_iff (A : Set (ℝ × ℝ)) (u v y z : ℝ) :
    corners A u v y z ↔ (u,y) ∈ A ∧ (v,y) ∈ A ∧ (v,z) ∈ A ∧ (u,z) ∈ A := by
  simp only [corners, Set.insert_subset_iff, Set.singleton_subset_iff]

theorem horizontal_bound {A : Set (ℝ × ℝ)} (hA : IsOpen A) (hs : A ⊆ unitBox)
    {R t : ℝ} (cap : areaCap A R) (ht : 0 < t) :
    volume (overlap A t) ≤ ENNReal.ofReal (R/t) * ENNReal.ofReal (1-t) := by
  classical
  let J := Icc (0:ℝ) (1-t)
  let B := overlap A t
  let row := fun y : ℝ => (fun x : ℝ => (x,y)) ⁻¹' B
  have bound y : volume (row y) ≤ J.indicator (fun _ => ENNReal.ofReal (R/t)) y := by
    by_cases hy : y ∈ J
    · rw [indicator_of_mem hy]
      apply measure_le_span
      · exact ⟨1,fun x hx => (hs hx.1).1.2⟩
      · intro u hu v hv
        have hc := cap u v y (y+t) ((corner_iff ..).mpr ⟨hu.1,hv.1,hv.2,hu.2⟩)
        rw [show y-(y+t) = -t by ring, abs_neg,abs_of_pos ht] at hc
        exact (le_div_iff₀ ht).mpr hc
    · have empty : row y = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have lo := (hs hx.1).2.1
        have hi := (hs hx.2).2.2
        exact hy ⟨lo,by change y+t ≤ 1 at hi; linarith⟩
      simp [empty]
  rw [Measure.volume_eq_prod ℝ ℝ,Measure.prod_apply_symm (overlap_open hA t).measurableSet]
  apply le_trans (lintegral_mono bound)
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
  simp [Real.volume_Icc]

theorem area_bound {A : Set (ℝ × ℝ)} (hA : IsOpen A) (hs : A ⊆ unitBox)
    (fibres : ∀ x, (vertical A x).OrdConnected) {R t : ℝ} (rpos : 0 ≤ R)
    (cap : areaCap A R) (ht : 0 < t) (small : t ≤ 1) :
    t*((volume A).toReal-t) ≤ R*(1-t) := by
  have up := horizontal_bound hA hs cap ht
  have both := (loss hA hs fibres ht.le).trans (add_le_add_left up (ENNReal.ofReal t))
  have fin : ENNReal.ofReal (R/t)*ENNReal.ofReal (1-t)+ENNReal.ofReal t ≠ ∞ := by finiteness
  have real := (ENNReal.toReal_le_toReal (volume_finite hs) fin).mpr both
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg rpos ht.le),ENNReal.toReal_ofReal (sub_nonneg.mpr small),
    ENNReal.toReal_ofReal ht.le] at real
  have h : (volume A).toReal-t ≤ R*(1-t)/t := by rw [mul_div_right_comm]; linarith
  have z := (le_div_iff₀ ht).mp h
  linarith

end Green85IntervalRectangleCap

#print axioms Green85IntervalRectangleCap.corners
#print axioms Green85IntervalRectangleCap.areaCap
#print axioms Green85IntervalRectangleCap.corner_iff
#print axioms Green85IntervalRectangleCap.horizontal_bound
#print axioms Green85IntervalRectangleCap.area_bound
