import SpectralSingleUniformHole

/-! # Holes for a uniformly bounded number of translates -/

namespace NowhereDenseSpectralSet.Packings
open Metric Set

/-- The hole radius is uniform over the locations of both the centers and the window. -/
theorem finite_uniform_holes {d : ℕ} {Ω : Set (Space d)} (hb : Bornology.IsBounded Ω)
    (hd : IsNowhereDense Ω) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ (z : Space d) (F : Finset (Space d)), F.card ≤ m →
      ∃ w : Space d, ball w δ ⊆ ball z r \ ⋃ t ∈ F, translateSet Ω t := by
  classical
  induction m generalizing r with
  | zero =>
    refine ⟨r,hr,le_rfl,fun z F hc ↦ ?_⟩
    have emp : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    subst F
    exact ⟨z,by simp⟩
  | succ m ih =>
    obtain ⟨a,ha,ar,one⟩ := translated_hole hb hd r hr
    obtain ⟨δ,hδ,da,all⟩ := ih a ha
    refine ⟨δ,hδ,da.trans ar,fun z F hc ↦ ?_⟩
    rcases F.eq_empty_or_nonempty with hF|⟨t,ht⟩
    · subst F
      exact ⟨z,by simpa using (ball_subset_ball (x:=z) (da.trans ar))⟩
    · obtain ⟨u,sub⟩ := one z t
      have hc' : (F.erase t).card ≤ m := by rw [Finset.card_erase_of_mem ht]; omega
      obtain ⟨w,rest⟩ := all u (F.erase t) hc'
      refine ⟨w,fun x hx ↦ ⟨(sub (rest hx).1).1,?_⟩⟩
      intro h
      obtain ⟨v,hv,xv⟩ := mem_iUnion₂.mp h
      by_cases e : v = t
      · exact (sub (rest hx).1).2 (e ▸ xv)
      · exact (rest hx).2 (mem_iUnion₂.mpr ⟨v,Finset.mem_erase.mpr ⟨e,hv⟩,xv⟩)

end NowhereDenseSpectralSet.Packings

#print axioms NowhereDenseSpectralSet.Packings.finite_uniform_holes
