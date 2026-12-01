import Green70ExtremeBlockerMatching

/-! # Visibility after removing the extreme vertices of a finite point set -/

namespace Green70ExtremeLayerGeometry

open Set
open scoped Classical

abbrev Point := ℝ × ℝ

noncomputable def vertices (Q : Finset Point) : Finset Point :=
  Q.filter (fun y => y ∈ (convexHull ℝ (Q : Set Point)).extremePoints ℝ)

noncomputable def core (Q : Finset Point) : Finset Point := Q \ vertices Q

def AmbientClosed (P Q : Finset Point) : Prop :=
  ∀ b ∈ P, b ∈ convexHull ℝ (Q : Set Point) → b ∈ Q

def Sees (P : Finset Point) (x y : Point) : Prop := ∀ b ∈ P, b ∉ openSegment ℝ x y

theorem sees_symm {P : Finset Point} {x y : Point} (h : Sees P x y) : Sees P y x := by
  intro b hb
  rw [openSegment_symm]
  exact h b hb

theorem closed_core {P Q : Finset Point} (h : AmbientClosed P Q) :
    AmbientClosed P (core Q) := by
  intro b hb hbc
  have hi : convexHull ℝ ((core Q : Finset Point) : Set Point) ⊆ convexHull ℝ (Q : Set Point) :=
    convexHull_mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have hQ := h b hb (hi hbc)
  refine Finset.mem_sdiff.mpr ⟨hQ,?_⟩
  intro he
  have hv := (Finset.mem_filter.mp he).2
  have hsmall := inter_extremePoints_subset_extremePoints_of_subset hi ⟨hbc,hv⟩
  exact (Finset.mem_sdiff.mp (extremePoints_convexHull_subset hsmall)).2 he

theorem blocked_from_point {P Q : Finset Point} (h : AmbientClosed P Q)
    {x : Point} (hx : x ∈ Q) :
    ((vertices Q).filter (fun y => x ≠ y ∧ ¬ Sees P x y)).card ≤ ((core Q).erase x).card := by
  classical
  let B := (vertices Q).filter (fun y => x ≠ y ∧ ¬ Sees P x y)
  have hblock (y : B) : ∃ b ∈ (core Q).erase x, b ∈ openSegment ℝ x y.val := by
    obtain ⟨hy,hxy,hns⟩ := Finset.mem_filter.mp y.property
    unfold Sees at hns
    push Not at hns
    obtain ⟨b,hb,hseg⟩ := hns
    have hxQ := hx
    have hyQ := (Finset.mem_filter.mp hy).1
    have hbc : b ∈ convexHull ℝ (Q : Set Point) := segment_subset_convexHull (𝕜 := ℝ)
      hxQ hyQ (openSegment_subset_segment _ _ _ hseg)
    have hbx : b ≠ x := by
      rintro rfl
      exact hxy (left_mem_openSegment_iff.1 hseg)
    refine ⟨b,Finset.mem_erase.mpr ⟨hbx,Finset.mem_sdiff.mpr ⟨h b hb hbc,?_⟩⟩,hseg⟩
    intro he
    have hv := (Finset.mem_filter.mp he).2
    have hab := (mem_extremePoints.mp hv).2 _ (subset_convexHull ℝ _ hxQ)
      _ (subset_convexHull ℝ _ hyQ) hseg
    exact hxy (hab.1.trans hab.2.symm)
  choose f hf hs using hblock
  let F (y : B) : (core Q).erase x := ⟨f y,hf y⟩
  apply Finset.card_le_card_of_injective (f := F)
  intro y z heq
  have he : f y = f z := congrArg Subtype.val heq
  have hy := Finset.mem_filter.mp y.property
  have hz := Finset.mem_filter.mp z.property
  apply Subtype.ext
  exact Green70ExtremeBlockerMatching.endpoint_unique
    (subset_convexHull ℝ _ hx) ((Finset.mem_filter.mp hy.1).2)
    ((Finset.mem_filter.mp hz.1).2) hy.2.1 hz.2.1 (hs y) (he ▸ hs z)

theorem blocked_neighbours {P Q : Finset Point} (h : AmbientClosed P Q)
    {x : Point} (hx : x ∈ vertices Q) :
    ((vertices Q).filter (fun y => x ≠ y ∧ ¬ Sees P x y)).card ≤ (core Q).card :=
  (blocked_from_point h (Finset.mem_filter.mp hx).1).trans (Finset.card_le_card (Finset.erase_subset ..))

end Green70ExtremeLayerGeometry

#print axioms Green70ExtremeLayerGeometry.Point
#print axioms Green70ExtremeLayerGeometry.vertices
#print axioms Green70ExtremeLayerGeometry.core
#print axioms Green70ExtremeLayerGeometry.AmbientClosed
#print axioms Green70ExtremeLayerGeometry.Sees
#print axioms Green70ExtremeLayerGeometry.sees_symm
#print axioms Green70ExtremeLayerGeometry.closed_core
#print axioms Green70ExtremeLayerGeometry.blocked_from_point
#print axioms Green70ExtremeLayerGeometry.blocked_neighbours
