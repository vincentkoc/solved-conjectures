import Green70LayerSizeProfile

/-! # Convex depth measured by successively removing extreme vertices -/

namespace Green70PeelingDepth

open Green70ExtremeLayerGeometry Green70LayerSizeProfile
open scoped Classical

theorem vertex_exists {Q : Finset Point} (h : Q.Nonempty) : (vertices Q).Nonempty := by
  obtain ⟨q,hq⟩ := h
  have hH : (convexHull ℝ (Q : Set Point)).Nonempty :=
    ⟨q,subset_convexHull ℝ (Q : Set Point) hq⟩
  obtain ⟨p,hp⟩ := (Q.finite_toSet.isCompact_convexHull ℝ).extremePoints_nonempty hH
  exact ⟨p,Finset.mem_filter.mpr ⟨extremePoints_convexHull_subset hp,hp⟩⟩

theorem core_lt {Q : Finset Point} (h : Q.Nonempty) : (core Q).card < Q.card := by
  have he := Finset.card_sdiff_add_card_eq_card (s := vertices Q) (t := Q) (Finset.filter_subset ..)
  have hp := Finset.card_pos.mpr (vertex_exists h)
  unfold core
  omega

theorem exhausted (h : ℕ) (Q : Finset Point) (hb : Q.card ≤ h) : after h Q = ∅ := by
  induction h generalizing Q with
  | zero => simpa [after] using (Finset.card_eq_zero.mp (show Q.card = 0 by omega))
  | succ h ih =>
    apply ih
    by_cases hq : Q.Nonempty
    · have := core_lt hq
      omega
    · have he : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hq
      simp [he,core]

noncomputable def depth (P : Finset Point) : ℕ :=
  Nat.find (show ∃ h, after h P = ∅ from ⟨P.card,exhausted _ _ le_rfl⟩)

theorem after_depth (P : Finset Point) : after (depth P) P = ∅ := by
  unfold depth
  exact Nat.find_spec (p := fun h => after h P = ∅) _

theorem depth_min {P : Finset Point} {h : ℕ} (hh : after h P = ∅) : depth P ≤ h :=
  Nat.find_min' _ hh

theorem depth_profile (P : Finset Point) : P.card+1 ≤ profileProduct P (depth P) P := by
  simpa [after_depth] using profile_bound P (depth P) P (fun _ hb _ => hb)

theorem depth_power (P : Finset Point) : P.card+1 ≤ (visibleSize P P+1)^(depth P) :=
  (depth_profile P).trans (profile_le_power P (depth P) Finset.Subset.rfl)

end Green70PeelingDepth

#print axioms Green70PeelingDepth.vertex_exists
#print axioms Green70PeelingDepth.core_lt
#print axioms Green70PeelingDepth.exhausted
#print axioms Green70PeelingDepth.depth
#print axioms Green70PeelingDepth.after_depth
#print axioms Green70PeelingDepth.depth_min
#print axioms Green70PeelingDepth.depth_profile
#print axioms Green70PeelingDepth.depth_power
