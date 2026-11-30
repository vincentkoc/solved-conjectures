import PollockCubicValueSet

/-! Many choices of second coordinate have a smooth first coordinate. -/
namespace PollocksConjecture.LocalPairs

open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def smoothSeconds (t : F) : Finset F := by
  classical
  exact univ.filter fun y => ∃ x, cubic x+cubic y=t ∧ 3*x^2≠1

theorem smooth_seconds_lower (three : (3:F)≠0) (t : F) :
    Fintype.card F ≤ 3*(smoothSeconds t).card+2 := by
  classical
  let A := values F
  let B := A.image (t-·)
  have cardB : B.card=A.card := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have cardU := card_le_univ (A ∪ B)
  have add := card_union_add_card_inter A B
  have lower : 2*Fintype.card F ≤ 3*A.card+1 := cubic_image_lower three
  have sub : A ∩ B ⊆ (smoothSeconds t).image cubic := by
    intro v hv
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    obtain ⟨y,_,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,heq⟩ := mem_image.mp hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    have sum : cubic x+cubic y=t := by linear_combination -heq
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    by_cases crit : 3*x^2=1
    · obtain ⟨h,reg⟩ := diagonal_replacement three crit
      exact ⟨-2*x,by rw [h]; exact sum,reg⟩
    · exact ⟨x,sum,crit⟩
  have count := (card_le_card sub).trans card_image_le
  omega

#print axioms PollocksConjecture.LocalPairs.smooth_seconds_lower

end PollocksConjecture.LocalPairs
