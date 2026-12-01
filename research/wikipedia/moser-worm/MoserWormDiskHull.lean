import MoserWormFamilyCover
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology

/-! A convex finite-test candidate can be reduced to a disk and finitely many points. -/

set_option pp.fullNames true

namespace MoserWorm.FiniteTests

open Set Metric

def hull (c : Plane) (V : Finset Plane) : Set Plane :=
  convexHull ℝ (closedBall c radius ∪ (V : Set Plane))

theorem hull_inball (c : Plane) (V : Finset Plane) : closedBall c radius ⊆ hull c V :=
  Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)

private theorem compact_join {S T : Set Plane} (hS : IsCompact S) (hT : IsCompact T) :
    IsCompact (convexJoin ℝ S T) := by
  let F : ℝ × (Plane × Plane) → Plane := fun p => (1-p.1) • p.2.1 + p.1 • p.2.2
  have hc : Continuous F := by unfold F; fun_prop
  have he : convexJoin ℝ S T = F '' (Icc (0 : ℝ) 1 ×ˢ (S ×ˢ T)) := by
    ext x
    rw [mem_convexJoin]
    constructor
    · rintro ⟨s, hs, t, ht, hx⟩
      rw [segment_eq_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨(a,s,t), ⟨ha, hs, ht⟩, rfl⟩
    · rintro ⟨⟨a,s,t⟩, ⟨ha, hs, ht⟩, rfl⟩
      exact ⟨s, hs, t, ht, by rw [segment_eq_image]; exact ⟨a, ha, rfl⟩⟩
  rw [he]
  exact (isCompact_Icc.prod (hS.prod hT)).image hc

theorem hull_compact (c : Plane) (V : Finset Plane) : IsCompact (hull c V) := by
  classical
  by_cases hV : V.Nonempty
  · rw [hull, convexHull_union (Metric.nonempty_closedBall.mpr radius_pos.le) (by simpa using hV)]
    rw [(convex_closedBall c radius).convexHull_eq]
    exact compact_join (isCompact_closedBall _ _) (V.finite_toSet.isCompact_convexHull ℝ)
  · have hv := Finset.not_nonempty_iff_eq_empty.mp hV
    simp [hull, hv, (convex_closedBall c radius).convexHull_eq, isCompact_closedBall]

private theorem placement {A : Finset Plane} {X : Set Plane} (h : Fits (A : Set Plane) X) :
    ∃ B : Finset Plane, B.card ≤ A.card ∧ (B : Set Plane) ⊆ X ∧ Fits (A : Set Plane) B := by
  classical
  obtain ⟨e, v, he, hw⟩ := h
  let B := A.image fun z => e.symm (z-v)
  refine ⟨B, Finset.card_image_le, ?_, e, v, he, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, hyz⟩ := hw hz
    change e y + v = z at hyz
    simpa [← hyz] using hy
  · intro z hz
    exact ⟨e.symm (z-v), Finset.mem_image.mpr ⟨z, hz, rfl⟩, by simp⟩

theorem finite_hull {m : ℕ} {X : Set Plane} (hX : Convex ℝ X) {c : Plane}
    (hc : closedBall c radius ⊆ X) (hp : Passes m X) :
    ∃ V : Finset Plane, V.card ≤ 9^m * (m+1) ∧ hull c V ⊆ X ∧ Passes m (hull c V) := by
  classical
  have each (A : Finset Plane) : ∃ B : Finset Plane, B.card ≤ A.card ∧
      (A ∈ tests m → (B : Set Plane) ⊆ X ∧ Fits (A : Set Plane) B) := by
    by_cases ha : A ∈ tests m
    · obtain ⟨B, hb, hs, hf⟩ := placement (hp A ha)
      exact ⟨B, hb, fun _ => ⟨hs, hf⟩⟩
    · exact ⟨∅, by simp, fun h => (ha h).elim⟩
  choose B hsize hB using each
  let V := (tests m).biUnion B
  have sub (A : Finset Plane) (ha : A ∈ tests m) : (B A : Set Plane) ⊆ hull c V := by
    intro z hz
    apply subset_convexHull ℝ _
    exact Or.inr (Finset.mem_biUnion.mpr ⟨A, ha, hz⟩)
  refine ⟨V, ?_, convexHull_min (Set.union_subset hc ?_) hX, ?_⟩
  · exact ((tests m).card_biUnion_le_card_mul B (m+1) (fun A ha =>
      (hsize A).trans (test_size_and_worm m A ha).1)).trans
      (Nat.mul_le_mul_right _ (tests_card m))
  · intro z hz
    obtain ⟨A, ha, hz⟩ := Finset.mem_biUnion.mp hz
    exact (hB A ha).1 hz
  · intro A ha
    obtain ⟨e, v, he, hf⟩ := (hB A ha).2
    exact ⟨e, v, he, hf.trans (Set.image_mono (sub A ha))⟩

#print axioms hull_compact
#print axioms finite_hull

end MoserWorm.FiniteTests
