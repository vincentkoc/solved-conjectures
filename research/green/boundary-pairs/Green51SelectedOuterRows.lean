import Green51ExceptionalSizeProfile

/-! # Selecting the sizes of actual nonsumsets -/

open scoped Pointwise

namespace Green51ProfileLaws
open Finset Green51DirectionCounts Green51EventCounts Green51MatchingProfiles Green51HyperplaneRoots Green51FibreGraphs
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]

noncomputable def selected (G : Type*) [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
    (K : Finset ℕ) := (badRows G K).image (slab univ)

theorem selected_iff (S : Finset (ZMod 2 × G)) (K : Finset ℕ) :
    S∈selected G K ↔ (∀v,(0,v)∈S) ∧ (¬∃A,A+A=S) ∧ (rows S 1).card∈K := by
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨bad,hK⟩ := mem_filter.mp hB
    have full := (bad_families _).1 (mem_image.mpr ⟨B,bad,rfl⟩)
    exact ⟨full.1,full.2,by simpa [slab_rows] using hK⟩
  · rintro ⟨full,noRoot,size⟩
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ((bad_families _).2 ⟨full,noRoot⟩)
    exact mem_image.mpr ⟨B,mem_filter.mpr ⟨hB,by simpa [slab_rows] using size⟩,rfl⟩

theorem selected_card (K : Finset ℕ) : (selected G K).card=(badRows G K).card := by
  apply card_image_of_injective
  intro B D eq
  have h := congrArg (fun S => rows S 1) eq
  simpa [slab_rows] using h

theorem full_weight (m : ℕ) : weight m (range (m+1))=3^m := by
  calc
    _ = ∑ k∈range (m+1),2^k * 1^(m-k) * m.choose k := by
      unfold weight
      apply sum_congr rfl
      intro k _
      simp [Nat.mul_comm]
    _ = (2+1)^m := (add_pow 2 1 m).symm
    _ = 3^m := rfl

theorem weight_le (m : ℕ) (K : Finset ℕ) : weight m K≤3^m := by
  classical
  rw [←full_weight]
  calc
    weight m K = weight m (K ∩ range (m+1)) := by
      unfold weight
      symm
      exact sum_subset inter_subset_left fun k hk miss => by
        have lt : m<k := by
          by_contra! le
          exact miss (mem_inter.mpr ⟨hk,mem_range.mpr (by omega)⟩)
        simp [Nat.choose_eq_zero_of_lt lt]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)


end Green51ProfileLaws

#print axioms Green51ProfileLaws.selected
#print axioms Green51ProfileLaws.selected_iff
#print axioms Green51ProfileLaws.selected_card
#print axioms Green51ProfileLaws.full_weight
#print axioms Green51ProfileLaws.weight_le
