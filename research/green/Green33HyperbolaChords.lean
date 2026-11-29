import Mathlib

/-! Secants of the split hyperbola, as in Fitch and Jamison, §2. -/

open Finset
open scoped Classical

namespace Green33Hyperbola

variable {F : Type*} [Field F]

/-- An attained finite slope uses two points with different first coordinates. -/
def HasSlope (S : Finset (F × F)) (m : F) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a.1 ≠ b.1 ∧ a.2 - b.2 = m * (a.1 - b.1)

/-- All finite slopes and the vertical direction are determined by secants. -/
def AllDirections (S : Finset (F × F)) : Prop :=
  (∀ m : F, HasSlope S m) ∧ ∃ a ∈ S, ∃ b ∈ S, a.1 = b.1 ∧ a.2 ≠ b.2

def point (x : Fˣ) : F × F := (x, ↑x⁻¹)

theorem point_injective : Function.Injective (point (F := F)) :=
  fun _ _ h => Units.ext (congrArg Prod.fst h)

/-- For distinct parameters a non-axis secant has inverse negative slope equal to their product. -/
theorem chord_iff (x y t : Fˣ) (h : x ≠ y) :
    (point x).2 - (point y).2 = -(↑t : F)⁻¹ * ((point x).1 - (point y).1) ↔ x*y=t := by
  have hxy : (x:F) ≠ (y:F) := fun e => h (Units.ext e)
  simp only [point, Units.val_inv_eq_inv_val]
  rw [← Units.val_inj]
  simp only [Units.val_mul]
  field_simp [x.ne_zero,y.ne_zero,t.ne_zero]
  constructor
  · intro eq
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy) (b := (x:F)*y) (c := (t:F))
    linear_combination eq
  · intro eq
    rw [← eq]
    ring

theorem chart_nonzero (a : F × F) (h : a.1 * a.2 = 1) :
    ∃ x : Fˣ, point x = a := by
  obtain ⟨x,y⟩ := a
  change x*y=1 at h
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one h
  refine ⟨Units.mk0 x hx, Prod.ext rfl ?_⟩
  change x⁻¹=y
  exact inv_eq_of_mul_eq_one_right h

/-- One corner off the hyperbola provides the horizontal and vertical secants. -/
theorem one_corner (S : Finset Fˣ)
    (full : ∀ t : Fˣ, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x*y=t) :
    ∃ T : Finset (F × F), AllDirections T ∧
      S.image point ⊆ T ∧ T.card ≤ S.card+1 ∧
      (T.filter (fun v => v.1*v.2 ≠ 1)).card ≤ 1 := by
  classical
  obtain ⟨u,hu,v,hv,huv,_⟩ := full 1
  let D := S.image point
  let c : F × F := ((u:F),↑v⁻¹)
  let T := insert c D
  have sub : D ⊆ T := subset_insert _ _
  have mem {x : Fˣ} (h : x ∈ S) : point x ∈ T := sub (mem_image_of_mem _ h)
  have cm : c ∈ T := mem_insert_self _ _
  have uv : (u:F) ≠ (v:F) := fun e => huv (Units.ext e)
  refine ⟨T,⟨?_,?_⟩,sub,(card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1),?_⟩
  · intro m
    by_cases h : m=0
    · subst m
      exact ⟨c,cm,point v,mem hv,uv,by simp [c,point]⟩
    let t : Fˣ := Units.mk0 (-m⁻¹) (neg_ne_zero.mpr (inv_ne_zero h))
    obtain ⟨x,hx,y,hy,ne,eq⟩ := full t
    have sl := (chord_iff x y t ne).2 eq
    refine ⟨point x,mem hx,point y,mem hy,fun e => ne (Units.ext e),?_⟩
    simpa [t] using sl
  · refine ⟨c,cm,point u,mem hu,rfl,?_⟩
    change (↑v⁻¹:F) ≠ ↑u⁻¹
    exact fun e => huv (inv_injective (Units.ext e).symm)
  · have hsub : T.filter (fun v => v.1*v.2 ≠ 1) ⊆ {c} := by
      intro a ha
      obtain ⟨ha,hn⟩ := mem_filter.mp ha
      rcases mem_insert.mp ha with rfl | h
      · simp
      obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact (hn (by simp [point])).elim
    simpa using card_le_card hsub

end Green33Hyperbola

#print axioms Green33Hyperbola.point_injective
#print axioms Green33Hyperbola.chord_iff
#print axioms Green33Hyperbola.chart_nonzero
#print axioms Green33Hyperbola.one_corner
