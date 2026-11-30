import Green85IntervalSliceBounds

/-! # The area of intersections with vertical translates -/

namespace Green85IntervalOverlap

open Set MeasureTheory Green85IntervalSliceBounds
open scoped ENNReal

def unitBox : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

def vertical (A : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := (Prod.mk x) ⁻¹' A

def overlap (A : Set (ℝ × ℝ)) (t : ℝ) : Set (ℝ × ℝ) :=
  A ∩ (fun p => (p.1,p.2+t)) ⁻¹' A

theorem overlap_open {A : Set (ℝ × ℝ)} (hA : IsOpen A) (t : ℝ) : IsOpen (overlap A t) :=
  hA.inter (hA.preimage (by fun_prop))

theorem overlap_sub (A : Set (ℝ × ℝ)) (t : ℝ) : overlap A t ⊆ A := inter_subset_left

theorem volume_finite {A : Set (ℝ × ℝ)} (hs : A ⊆ unitBox) : volume A ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (measure_mono hs)
  rw [unitBox,Measure.volume_eq_prod,Measure.prod_prod]
  norm_num [Real.volume_Icc]

/-- A vertical translation of size t loses at most t area from an interval-fibred set. -/
theorem loss {A : Set (ℝ × ℝ)} (hA : IsOpen A) (hs : A ⊆ unitBox)
    (fibres : ∀ x, (vertical A x).OrdConnected) {t : ℝ} (ht : 0 ≤ t) :
    volume A ≤ volume (overlap A t) + ENNReal.ofReal t := by
  classical
  let I := Icc (0 : ℝ) 1
  have bound x : volume (vertical A x) ≤ volume (vertical (overlap A t) x) +
      I.indicator (fun _ => ENNReal.ofReal t) x := by
    by_cases hi : x ∈ I
    · rw [indicator_of_mem hi]
      apply interval_measure (fibres x) _ ht
      exact ⟨1, fun y hy => (hs hy).2.2⟩
    · have empty : vertical A x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hi (hs hy).1
      simp [empty]
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply hA.measurableSet,
    Measure.prod_apply (overlap_open hA t).measurableSet]
  calc
    _ ≤ ∫⁻ x, volume (vertical (overlap A t) x) + I.indicator (fun _ => ENNReal.ofReal t) x :=
      lintegral_mono bound
    _ = _ := by
      rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Icc),
        lintegral_indicator measurableSet_Icc]
      simp [vertical,Real.volume_Icc]

end Green85IntervalOverlap

#print axioms Green85IntervalOverlap.unitBox
#print axioms Green85IntervalOverlap.vertical
#print axioms Green85IntervalOverlap.overlap
#print axioms Green85IntervalOverlap.overlap_open
#print axioms Green85IntervalOverlap.overlap_sub
#print axioms Green85IntervalOverlap.volume_finite
#print axioms Green85IntervalOverlap.loss
