import Green53CoordinateColouring
import Green53WalshLayerExpansion

/-! # Assigning sparse characters to properly coloured coordinates -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J]

noncomputable def incidents (S : E → Finset J) (j : J) : Finset E :=
  univ.filter fun e => j∈S e

theorem orient_supports (S : E → Finset J) (non : ∀ e, (S e).Nonempty) (B D : ℕ)
    (width : ∀ e, (S e).card ≤ B) (degree : ∀ j, (incidents S j).card ≤ D) :
    ∃ (col : J → ℕ) (v : E → J), (∀ j, col j < D*B+1) ∧
      oriented S v col ∧ ∀ j, (fiber v j).card ≤ D := by
  classical
  let N (j:J) := (incidents S j).biUnion S
  have size (j:J) : (N j).card ≤ D*B := by
    calc
      _ ≤ ∑ e∈incidents S j,(S e).card := card_biUnion_le
      _ ≤ ∑ _e∈incidents S j,B := sum_le_sum fun e _ => width e
      _ = (incidents S j).card*B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (degree j)
  have symm (j h:J) (inN : h∈N j) : j∈N h := by
    obtain ⟨e,he,hh⟩ := mem_biUnion.mp inN
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hh⟩,(mem_filter.mp he).2⟩
  obtain ⟨col,range_ok,proper⟩ := colour_neighbourhoods N (D*B) size symm
  choose v hv maximal using fun e => exists_max_image (S e) col (non e)
  refine ⟨col,v,range_ok,fun e => ⟨hv e,?_⟩,?_⟩
  · intro h hh ne
    apply lt_of_le_of_ne (maximal e h hh)
    exact proper _ _ ne (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hv e⟩,hh⟩)
  · intro j
    apply le_trans _ (degree j)
    apply card_le_card
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2 ▸ hv e⟩
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.incidents
#print axioms Green53SparseFrameReadings.orient_supports
