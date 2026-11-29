import Green33ReflectionTradeoff

/-! A single unpaired set controls every signed sum/difference fiber error. -/
namespace Green33AsymmetricGap
open Finset Green33ReflectionRigidity Green33Multiplicity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def unpaired (A : Finset G) (c : G) := (A\reflectedPart A c).card

theorem finish_card (A : Finset G) (t : G) :
    (A.filter fun a => a-t∈A).card=diffReps A t := by
  unfold diffReps
  apply card_bij' (fun a _ => (a,a-t)) (fun p _ => p.1)
  · intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,by dsimp;abel⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨p,eq⟩ := mem_filter.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp p
    exact mem_filter.mpr ⟨ha,by dsimp at eq ⊢;rw [←eq];simpa using hb⟩
  · intro a _;rfl
  · rintro ⟨a,b⟩ hab
    have e := (mem_filter.mp hab).2
    dsimp at e ⊢
    rw [←e];simp

/-- Compared at the same center, the ordered sum count can exceed the
difference count only through labels with no reflected partner. -/
theorem fiber_le (A : Finset G) (c t : G) :
    reps A (c+t)≤diffReps A t+unpaired A c := by
  let S := reflectedPart A (c+t)
  let D := A.filter fun a => a-t∈A
  have bad : (S\D).card≤unpaired A c := by
    apply card_le_card_of_injOn (fun a => c+t-a)
    · intro a ha
      obtain ⟨h,miss⟩ := mem_sdiff.mp ha
      have h' : a∈A ∧ c+t-a∈A := mem_filter.mp h
      refine mem_sdiff.mpr ⟨h'.2,?_⟩
      intro partner
      apply miss
      apply mem_filter.mpr
      refine ⟨h'.1,?_⟩
      have e := (mem_filter.mp partner).2
      rwa [show c-(c+t-a)=a-t by abel] at e
    · intro a _ b _ e;exact sub_right_injective e
  have count := card_sdiff_add_card_inter S D
  have meet := card_le_card (inter_subset_right (s₁:=S) (s₂:=D))
  have ds : D.card=diffReps A t := finish_card A t
  have ss : S.card=reps A (c+t) := card_reflectedPart A (c+t)
  omega

#print axioms finish_card
#print axioms fiber_le
end Green33AsymmetricGap
