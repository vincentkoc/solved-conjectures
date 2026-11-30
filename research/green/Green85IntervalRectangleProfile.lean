import Green85IntervalStripArea

/-! # The exact extremal profile for sets with interval vertical sections -/

namespace Green85IntervalRectangleProfile

open Set MeasureTheory Real Green85IntervalOverlap Green85IntervalRectangleCap
  Green85IntervalOptimalCap Green85IntervalDiagonalBand Green85IntervalStripArea

def areas (A : Set (ℝ × ℝ)) : Set ℝ :=
  {s | ∃ u v y z : ℝ, corners A u v y z ∧ s = |u-v| * |y-z|}

noncomputable def largest (A : Set (ℝ × ℝ)) := sSup (areas A)

def admissible (A : Set (ℝ × ℝ)) : Prop :=
  IsOpen A ∧ A ⊆ unitBox ∧ A.Nonempty ∧ ∀ x, (vertical A x).OrdConnected

theorem zero_area {A : Set (ℝ × ℝ)} (ne : A.Nonempty) : 0 ∈ areas A := by
  obtain ⟨⟨x,y⟩,xy⟩ := ne
  exact ⟨x,x,y,y,(corner_iff ..).mpr ⟨xy,xy,xy,xy⟩,by simp⟩

theorem areas_bounded {A : Set (ℝ × ℝ)} (hs : A ⊆ unitBox) : BddAbove (areas A) := by
  refine ⟨1,?_⟩
  rintro s ⟨u,v,y,z,hc,rfl⟩
  obtain ⟨a,_,b,_⟩ := (corner_iff ..).mp hc
  have l := hs a
  have h := hs b
  have dx : |u-v| ≤ 1 := abs_le.mpr ⟨by linarith [l.1.1,h.1.2],by linarith [l.1.2,h.1.1]⟩
  have dy : |y-z| ≤ 1 := abs_le.mpr ⟨by linarith [l.2.1,h.2.2],by linarith [l.2.2,h.2.1]⟩
  simpa using mul_le_mul dx dy (abs_nonneg _) zero_le_one

theorem cap_sup {A : Set (ℝ × ℝ)} (hs : A ⊆ unitBox) : areaCap A (largest A) :=
  fun u v y z hc => le_csSup (areas_bounded hs) ⟨u,v,y,z,hc,rfl⟩

theorem profile_bound {A : Set (ℝ × ℝ)} (adm : admissible A) :
    (radius (volume A).toReal)^2 ≤ largest A := by
  obtain ⟨op,hs,ne,fib⟩ := adm
  have pos := ENNReal.toReal_pos (op.measure_pos volume ne).ne' (volume_finite hs)
  obtain ⟨rp,rt,mass⟩ := radius_properties pos (box_mass hs)
  exact optimized op hs fib rp rt mass (le_csSup (areas_bounded hs) (zero_area ne)) (cap_sup hs)

theorem strip_profile {r : ℝ} (rp : 0 < r) (rt : r ≤ 1) : largest (strip r) = r^2 := by
  have box := strip_box r
  have ne := strip_nonempty rp
  apply le_antisymm
  · apply csSup_le ⟨0,zero_area ne⟩
    rintro s ⟨u,v,y,z,hc,rfl⟩
    exact strip_cap rp.le u v y z hc
  · exact optimized (strip_open r) box (strip_intervals r) rp rt (strip_mass rp.le rt)
      (le_csSup (areas_bounded box) (zero_area ne)) (cap_sup box)

/-- The minimum over sets is attained; the maximum over rectangles is a supremum. -/
theorem exact_profile {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) :
    IsLeast {M : ℝ | ∃ A : Set (ℝ × ℝ), admissible A ∧ (volume A).toReal = α ∧ largest A = M}
      ((radius α)^2) := by
  obtain ⟨rp,rt,mass⟩ := radius_properties ha ha1
  constructor
  · exact ⟨strip (radius α),⟨strip_open _,strip_box _,strip_nonempty rp,strip_intervals _⟩,
      (strip_mass rp.le rt).trans mass.symm,strip_profile rp rt⟩
  · rintro M ⟨A,had,vol,rfl⟩
    simpa only [← vol] using profile_bound had

end Green85IntervalRectangleProfile

#print axioms Green85IntervalRectangleProfile.areas
#print axioms Green85IntervalRectangleProfile.largest
#print axioms Green85IntervalRectangleProfile.admissible
#print axioms Green85IntervalRectangleProfile.zero_area
#print axioms Green85IntervalRectangleProfile.areas_bounded
#print axioms Green85IntervalRectangleProfile.cap_sup
#print axioms Green85IntervalRectangleProfile.profile_bound
#print axioms Green85IntervalRectangleProfile.strip_profile
#print axioms Green85IntervalRectangleProfile.exact_profile
