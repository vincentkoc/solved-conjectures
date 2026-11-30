import FormalConjectures.GreensOpenProblems.«85»

/-! # Sharp one-dimensional estimates for the two slices of a rectangle -/

namespace Green85IntervalSliceBounds

open Set MeasureTheory

def paired (S : Set ℝ) (t : ℝ) : Set ℝ := {y | y ∈ S ∧ y+t ∈ S}

/-- Only the final length-t segment of an interval can be lost on translation. -/
theorem loss_subset {S : Set ℝ} (interval : S.OrdConnected) (bounded : BddAbove S)
    {t : ℝ} (ht : 0 ≤ t) :
    S ⊆ paired S t ∪ Icc (sSup S-t) (sSup S) := by
  intro y hy
  by_cases hit : y+t ∈ S
  · exact Or.inl ⟨hy,hit⟩
  · refine Or.inr ⟨?_,le_csSup bounded hy⟩
    by_contra! outside
    have lt : y+t < sSup S := by linarith
    obtain ⟨z,hz,yz⟩ := exists_lt_of_lt_csSup ⟨y,hy⟩ lt
    exact hit (interval.out hy hz ⟨by linarith,yz.le⟩)

theorem interval_measure {S : Set ℝ} (interval : S.OrdConnected) (bounded : BddAbove S)
    {t : ℝ} (ht : 0 ≤ t) : volume S ≤ volume (paired S t) + ENNReal.ofReal t := by
  have bound := (measure_mono (μ := volume) (loss_subset interval bounded ht)).trans (measure_union_le _ _)
  simpa [Real.volume_Icc] using bound

theorem measure_le_span {S : Set ℝ} (bounded : BddAbove S) {L : ℝ}
    (diameter : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ L) : volume S ≤ ENNReal.ofReal L := by
  have sub : S ⊆ Icc (sSup S-L) (sSup S) := by
    intro x hx
    have top : sSup S ≤ x+L := csSup_le ⟨x,hx⟩ (fun y hy => by
      have h := le_trans (le_abs_self (y-x)) (diameter y hy x hx)
      linarith)
    exact ⟨by linarith,le_csSup bounded hx⟩
  simpa [Real.volume_Icc] using (measure_mono (μ := volume) sub)

end Green85IntervalSliceBounds

#print axioms Green85IntervalSliceBounds.paired
#print axioms Green85IntervalSliceBounds.loss_subset
#print axioms Green85IntervalSliceBounds.interval_measure
#print axioms Green85IntervalSliceBounds.measure_le_span
