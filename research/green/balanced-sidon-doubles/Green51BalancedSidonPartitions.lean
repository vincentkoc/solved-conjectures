import Green51SidonSubsetCounts

/-! # Balanced Sidon partitions avoiding an entire family of targets -/

open scoped Pointwise

open Finset
namespace Green51SidonThinning
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]

theorem balanced_partition (S : Finset G) (families : Finset (Finset G)) (t : ℕ)
    (sidon : unique_pairs S) (inside : ∀ U∈families,U⊆S+S)
    (size : ∀ U∈families,t^2+1<U.card)
    (capacity : (S.card+1)*(2*families.card)<2^t) :
    ∃ A⊆S,A.card=S.card/2 ∧ ∀ U∈families,(¬U⊆A+A) ∧ ¬U⊆(S\A)+(S\A) := by
  classical
  have forced (U) (hU : U∈families) : t≤(forced_labels S U).card := by
    have room := size U hU
    have up := size_forces (inside U hU)
    by_contra! h
    have sq := Nat.pow_le_pow_left h.le 2
    omega
  by_cases feasible : t≤S.card
  · let bad := families.biUnion (bad_parts S)
    have count : bad.card≤(2*families.card)*2^(S.card-t) := calc
      _ ≤ ∑ U∈families,(bad_parts S U).card := card_biUnion_le
      _ ≤ ∑ _∈families,2*2^(S.card-t) := by
        apply sum_le_sum
        intro U hU
        exact (bad_parts_count S U).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (forced U hU) _)))
      _ = _ := by simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    have lim : (S.card+1)*bad.card<2^S.card := calc
      _ ≤ ((S.card+1)*(2*families.card))*2^(S.card-t) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (S.card+1) count
      _ < 2^t*2^(S.card-t) := Nat.mul_lt_mul_of_pos_right capacity (by positivity)
      _ = _ := by rw [←pow_add];congr 1;omega
    have smaller : bad.card < (S.powersetCard (S.card/2)).card := by
      rw [card_powersetCard]
      exact Nat.lt_of_mul_lt_mul_left (lim.trans_le (middle_mass _))
    obtain ⟨A,ha,hgood⟩ := exists_mem_notMem_of_card_lt_card smaller
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ha
    refine ⟨A,sub,card,fun U hu => avoids_both sidon sub ?_⟩
    exact fun hit => hgood (mem_biUnion.mpr ⟨U,hu,hit⟩)
  · obtain ⟨A,sub,card⟩ := exists_subset_card_eq (Nat.div_le_self S.card 2)
    refine ⟨A,sub,card,fun U hU => ?_⟩
    exact (feasible ((forced U hU).trans (card_le_card (forced_subset S U)))).elim

end Green51SidonThinning

#print axioms Green51SidonThinning.balanced_partition
