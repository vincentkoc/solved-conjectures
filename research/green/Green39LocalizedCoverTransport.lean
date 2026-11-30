import Green39ContainedSampleRooting

/-! # Removing an adaptively chosen interval origin -/

open Finset Green39ContainedSampleRooting Green39TranslationRooting Green39DirectedGapMarks
open Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39LocalizedCoverTransport

theorem translated {p : ℕ} [NeZero p] (A S : Finset (ZMod p)) (z : ZMod p) (B : ℕ) :
    within (shift z S) B A ↔ within S B A := by
  suffices move : ∀ (S : Finset (ZMod p)) (z : ZMod p), within S B A → within (shift z S) B A by
    constructor
    · intro cover
      have h := move (shift z S) (-z) cover
      have back : shift (-z) (shift z S)=S := by
        ext y
        simp [shift,image_image]
      simpa only [back] using h
    · exact move S z
  rintro S z ⟨T,sub,size,cover⟩
  refine ⟨shift z T,image_subset_image sub,(card_image_le.trans size),eq_univ_of_forall fun x => ?_⟩
  have hx : x-z ∈ A+T := cover ▸ mem_univ _
  obtain ⟨a,ha,t,ht,eq⟩ := mem_add.mp hx
  exact mem_add.mpr ⟨a,ha,t+z,mem_image.mpr ⟨t,ht,rfl⟩,by linear_combination eq⟩

def movable {p : ℕ} [NeZero p] (m B : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ z : ZMod p, within (shift z (progression 1 m)) B A

theorem movable_iff {p : ℕ} [NeZero p] (m B : ℕ) (A : Finset (ZMod p)) :
    movable m B A ↔ within (progression 1 m) B A :=
  ⟨fun ⟨z,h⟩ => (translated _ _ z B).mp h,fun h => ⟨0,(translated _ _ 0 B).mpr h⟩⟩

theorem probability {p : ℕ} [NeZero p] (m B k : ℕ) :
    chance (movable (p:=p) m B) k = chance (within (progression (1:ZMod p) m) B) k := by
  rw [show movable (p:=p) m B=within (progression 1 m) B from funext fun A => propext (movable_iff m B A)]

theorem monotone {p m M b B : ℕ} [NeZero p] (short : m ≤ M) (cost : b ≤ B) (k : ℕ) :
    chance (movable (p:=p) m b) k ≤ chance (movable (p:=p) M B) k := by
  rw [probability,probability,chance,chance]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro A h
  obtain ⟨hk,T,sub,size,cover⟩ := mem_good.mp h
  exact mem_good.mpr ⟨hk,T,sub.trans (image_subset_image (range_mono short)),size.trans cost,cover⟩

#print axioms translated
#print axioms movable_iff
#print axioms probability
#print axioms monotone

end Green39LocalizedCoverTransport
