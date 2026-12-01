import Erdos478RestrictionLayers
import Erdos478RandomRestrictionShortfalls

/-! A uniform subset of at least half the indices has at most twice
the failure probability of independent half-retention for any
hereditary failure event. -/
namespace Erdos478.IndexRestrictions
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem majority_layers (V : Finset α) (m : ℕ) (half : V.card≤2*m+1) :
    2^V.card≤2*(V.powerset.filter (fun J ↦ J.card≤m)).card := by
  let lo := V.powerset.filter fun J ↦ J.card≤m
  let hi := V.powerset.filter fun J ↦ ¬J.card≤m
  have le : hi.card≤lo.card := by
    apply card_le_card_of_injOn (fun J ↦ V\J)
    · intro J hj
      obtain ⟨sub,no⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by rw [card_sdiff_of_subset (mem_powerset.mp sub)];omega⟩
    · intro A ha B hb eq
      simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ha).1),
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hb).1)] using congrArg (fun C ↦ V\C) eq
  have total : lo.card+hi.card=2^V.card := (card_filter_add_card_filter_not _).trans (card_powerset V)
  change 2^V.card≤2*lo.card
  omega

theorem hereditary_half_bound (V : Finset α) (P : Finset α → Prop)
    (down : ∀ {A B : Finset α},A⊆B → P B → P A) {m : ℕ} (hm : m≤V.card) (half : V.card≤2*m+1) :
    (layer V P m).card*2^V.card≤2*(V.powerset.filter P).card*V.card.choose m := by
  let sel (pred : Finset α → Prop) (A : Finset (Finset α)) := A.filter pred
  let ok (J : Finset α) := J.card≤m
  have le (i : ℕ) : (layer V P m).card*(sel ok (powersetCard i V)).card≤
      (layer V P i).card*V.card.choose m := by
    by_cases im : i≤m
    · have e : sel ok (powersetCard i V)=powersetCard i V := by
        ext J
        simp only [sel,mem_filter,ok]
        exact ⟨And.left,fun hj ↦ ⟨hj,(mem_powersetCard.mp hj).2.trans_le im⟩⟩
      rw [e,card_powersetCard]
      exact hereditary_layer_count V P down im hm
    · have e : sel ok (powersetCard i V)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro J hj
        simp only [sel,mem_filter,ok] at hj
        obtain ⟨h,h'⟩ := hj
        exact im (((mem_powersetCard.mp h).2).symm.trans_le h')
      simp [e]
  have count (pred : Finset α → Prop) :
      (sel pred V.powerset).card=∑ i∈range (V.card+1),(sel pred (powersetCard i V)).card := by
    dsimp only [sel]
    simp_rw [card_eq_sum_ones,sum_filter]
    simpa only [←card_eq_sum_ones V] using sum_powerset V (fun J ↦ if pred J then (1:ℕ) else 0)
  have total := sum_le_sum (s:=range (V.card+1)) (fun i _ ↦ le i)
  rw [←mul_sum,←count ok,←sum_mul] at total
  change _≤(∑ i∈range (V.card+1),(sel P (powersetCard i V)).card)*_ at total
  rw [←count P] at total
  have major := majority_layers V m half
  have mid : V.powerset.filter (fun J ↦ J.card≤m)=sel ok V.powerset := by ext J;simp [sel,ok]
  rw [mid] at major
  calc
    _ ≤ (layer V P m).card*(2*(sel ok V.powerset).card) := Nat.mul_le_mul_left _ major
    _ = 2*((layer V P m).card*(sel ok V.powerset).card) := by ring
    _ ≤ _ := by simpa [mul_assoc] using Nat.mul_le_mul_left 2 total

#print axioms majority_layers
#print axioms hereditary_half_bound
end Erdos478.IndexRestrictions
