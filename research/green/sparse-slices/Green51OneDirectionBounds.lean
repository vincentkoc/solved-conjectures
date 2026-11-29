import Green51NormalizedSliceCount

/-! # One-direction rows account for the first-moment deficit -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51DirectionCounts Green51EventCounts Green51ProfileLaws Green51BoundaryPairs Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem single_direction_bounds (q k : ℕ) (order : Fintype.card V=8*q) (pos : 0<k) :
    (uniqueRows V k).card ≤ (selected V {k}).card ∧
    2*(selected V {k}).card ≤ incidence q k + (uniqueRows V k).card := by
  have vp := Fintype.card_pos (α:=V)
  have big : 1<Fintype.card V := by omega
  have e := event_row_count (G:=V) big {k}
  have ne : 0≠k := by omega
  simp only [mem_singleton,ne,if_false,add_zero] at e
  rw [selected_card,←e]
  have eq : total (dirs V) (menu V {k}) miss 1=incidence q k := by
    rw [first_menu]
    have half : Fintype.card V/2=4*q := by omega
    rw [half]
    simp [incidence,base,dirs,weight,order,show 2*(2*q)=4*q by omega]
  rw [←eq,total_by_point]
  unfold exceptional uniqueRows
  simp only [card_filter,Nat.choose_one_right,mul_sum,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro B _
    change (if (missing B).card=1 then 1 else 0) ≤ (if (missing B).Nonempty then 1 else 0)
    split_ifs with h₁ h₂ h₂
    all_goals first | omega | exact (h₂ (card_pos.mp (by omega))).elim
  · apply sum_le_sum
    intro B _
    change 2*(if (missing B).Nonempty then 1 else 0) ≤ (missing B).card+(if (missing B).card=1 then 1 else 0)
    by_cases h : (missing B).Nonempty
    · have hp := card_pos.mpr h
      rw [if_pos h]
      split_ifs <;> omega
    · rw [if_neg h]
      exact Nat.zero_le _

end Green51SliceThreshold

#print axioms Green51SliceThreshold.single_direction_bounds
