import Green51MatchingProfiles
import Green51TwoTermHyperplaneCount

/-! # Counting selected sizes by their missing directions -/

open scoped Pointwise

namespace Green51ProfileLaws
open Finset Green51DirectionCounts Green51EventCounts Green51MatchingProfiles Green51HyperplaneRoots
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]

def menu (G : Type*) [Fintype G] [DecidableEq G] (K : Finset ℕ) : Finset (Finset G) :=
  univ.filter fun B => B.card∈K
noncomputable def miss (u : G) (B : Finset G) := u ∉ B+B
def weight (m : ℕ) (K : Finset ℕ) := ∑ k∈K, m.choose k * 2^k

theorem one_menu (u : G) (hu : u≠0) (K : Finset ℕ) :
    ((menu G K).filter (miss u)).card=weight (Fintype.card G/2) K := by
  classical
  let X := (menu G K).filter (miss u)
  have lands : (X:Set (Finset G)).MapsTo Finset.card K := by
    intro B h
    exact (mem_filter.mp (mem_filter.mp h).1).2
  change X.card=_
  rw [card_eq_sum_card_fiberwise lands]
  apply sum_congr rfl
  intro k hk
  rw [←matching_profile u hu]
  congr 1
  ext B
  simp only [X,menu,slice,mem_filter,mem_univ,true_and,miss]
  constructor
  · exact fun h => ⟨h.1.2,h.2⟩
  · exact fun h => ⟨⟨h.2 ▸ hk,h.1⟩,h.2⟩

theorem first_menu (K : Finset ℕ) :
    total (dirs G) (menu G K) miss 1 = (dirs G).card * weight (Fintype.card G/2) K := by
  classical
  calc
    _ = ∑ _T ∈ (dirs G).powersetCard 1, weight (Fintype.card G/2) K := by
      unfold total
      apply sum_congr rfl
      intro T hT
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hT
      obtain ⟨u,rfl⟩ := card_eq_one.mp card
      have hu := (mem_erase.mp (sub (mem_singleton_self _))).1
      rw [←one_menu u hu]
      congr 1
      ext B
      simp
    _ = _ := by simp

theorem second_menu (q : ℕ) (sz : Fintype.card G=8*q) (K : Finset ℕ) :
    total (dirs G) (menu G K) miss 2 ≤ (dirs G).card.choose 2 * 7^(2*q) := by
  rw [←second q sz]
  unfold moment total
  apply sum_le_sum
  intro T _
  apply card_le_card
  intro B hB
  simp only [mem_filter,mem_univ,true_and] at hB ⊢
  exact hB.2

theorem incidence_bounds (q : ℕ) (sz : Fintype.card G=8*q) (K : Finset ℕ) :
    exceptional (dirs G) (menu G K) miss ≤ (dirs G).card * weight (4*q) K ∧
      (dirs G).card * weight (4*q) K ≤ exceptional (dirs G) (menu G K) miss +
      (dirs G).card.choose 2 * 7^(2*q) := by
  classical
  have eq : Fintype.card G/2=4*q := by omega
  rw [←eq,←first_menu]
  constructor
  · unfold exceptional
    rw [total_by_point]
    simp only [Nat.choose_one_right,card_filter]
    apply sum_le_sum
    intro B _
    split_ifs with h
    · exact card_pos.mpr h
    · exact Nat.zero_le _
  · exact (short_bonferroni (dirs G) _ miss).1.trans (Nat.add_le_add_left (second_menu q sz K) _)

end Green51ProfileLaws

#print axioms Green51ProfileLaws.menu
#print axioms Green51ProfileLaws.miss
#print axioms Green51ProfileLaws.weight
#print axioms Green51ProfileLaws.one_menu
#print axioms Green51ProfileLaws.first_menu
#print axioms Green51ProfileLaws.second_menu
#print axioms Green51ProfileLaws.incidence_bounds
