import Green51PrivateOddCycleChoice
import Green51MatchingWalkSelections
import Green51FourPrivatePenalty

/-! # Choosing a matching plan at each number of private coordinates -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51MatchingParityExtremum Green51MatchingDeficits
open scoped BigOperators
namespace Green51PrivateMatchingMixing

def exceptional (p : ℕ) : ℚ := if p=0 ∨ p=3 then 0 else 1

theorem block_plan_of_four {β : Type*} [DecidableEq β] (P : Finset β) (Q : Edge → Finset β) (sub : ∀ e,Q e⊆P)
    (w t : ℚ) (hw : 0≤ w) (ht : 0≤ t) (limit : t≤1/2)
    (four_bound : P.card=4 → (∀ M,IsMatching M → M.card≤(bits Q M).card) →
      1+t≤ w*(∑ z∈P,penalty (edgeMarks Q z))) :
    ∃ v : Plan, Admissible Q v ∧ 9+t*exceptional P.card ≤ 2*(P.card:ℚ)+
      3*(gain Q v+active v/2)+w*(∑ z∈P,penalty (edgeMarks Q z)) := by
  classical
  let u : ℚ := ∑ z∈P,penalty (edgeMarks Q z)
  have pos : 0≤ u := sum_nonneg (fun _ _ => penalty_nonneg _)
  have pos' : 0≤ w*u := mul_nonneg hw pos
  have marked : exceptional P.card ≤ 1 := by unfold exceptional;split <;> norm_num
  have slack : t*exceptional P.card ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left marked ht
    linarith
  change ∃ v : Plan, Admissible Q v ∧ _ ≤ _+ w*u
  have hold (M : Finset Edge) (hm : IsMatching M)
      (h : 9+t*exceptional P.card ≤ 2*(P.card:ℚ)+3*((M.card:ℚ)-((bits Q M).card:ℚ))) :
      ∃ v : Plan, Admissible Q v ∧ 9+t*exceptional P.card ≤ 2*(P.card:ℚ)+
        3*(gain Q v+active v/2)+w*u := by
    refine ⟨.fixed M,hm,?_⟩
    simp only [gain,active,select,zero_div,add_zero]
    linarith
  by_cases zero : P.card=0
  · have incl := card_le_card ((bits_subset Q (factor 0)).trans
        (biUnion_subset.mpr (fun e _ => sub e)))
    apply hold _ (factor_eq 0).2
    simp only [zero,exceptional,if_pos,Or.inl rfl,(factor_eq 0).1,Nat.cast_ofNat,
      show (bits Q (factor 0)).card=0 by omega,Nat.cast_zero]
    norm_num
  by_cases one : P.card=1
  · rcases one_private_choice P one Q sub with ⟨M,hm,sz,clear⟩|⟨w,ok,clear⟩
    · apply hold M hm
      simp only [one,sz,clear,card_empty,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,sub_zero] at slack ⊢
      linarith
    · refine ⟨.cycle w,⟨ok,clear⟩,?_⟩
      simp only [gain,select,active,card_pair (ok 0).1,clear,card_empty,Nat.cast_zero,sub_zero]
      simp only [one,Nat.cast_one,Nat.cast_ofNat] at slack ⊢
      linarith
  by_cases two : P.card=2
  · obtain ⟨M,hm,h⟩ := two_coordinate_loss P two Q sub
    apply hold M hm
    have dr : ((bits Q M).card:ℚ)+2 ≤ (M.card:ℚ) := by exact_mod_cast h
    simp only [two,Nat.cast_ofNat] at slack ⊢
    linarith
  by_cases three : P.card=3
  · obtain ⟨M,hm,h⟩ := private_deficit P Q three.le sub
    apply hold M hm
    have dr : ((bits Q M).card:ℚ)+1 ≤ (M.card:ℚ) := by exact_mod_cast (show (bits Q M).card+1≤ M.card by omega)
    simp [three,exceptional]
    linarith
  by_cases four : P.card=4
  · by_cases expand : ∀ M,IsMatching M → M.card≤(bits Q M).card
    · have charged : 1+t≤ w*u := four_bound four expand
      refine ⟨.fixed ∅,by simp [Admissible,IsMatching],?_⟩
      have exc : exceptional P.card=1 := by norm_num [exceptional,four]
      have fourExc : exceptional 4=1 := by decide +kernel
      simp only [exc,four,fourExc,gain,select,active,bits,fold_empty,card_empty,Nat.cast_zero,
        Nat.cast_ofNat,sub_zero,zero_div,add_zero,mul_zero,mul_one]
      linarith
    · push_neg at expand
      obtain ⟨M,hm,h⟩ := expand
      have dr : ((bits Q M).card:ℚ)+1 ≤ (M.card:ℚ) := by exact_mod_cast (show (bits Q M).card+1≤ M.card by omega)
      apply hold M hm
      simp only [four,Nat.cast_ofNat] at slack ⊢
      linarith
  · apply hold ∅ (by simp [IsMatching])
    have big : (5:ℚ)≤(P.card:ℚ) := by exact_mod_cast (show 5 ≤ P.card by omega)
    simp only [bits,fold_empty,card_empty,Nat.cast_zero,sub_zero,mul_zero,add_zero]
    linarith

end Green51PrivateMatchingMixing

#print axioms Green51PrivateMatchingMixing.exceptional
#print axioms Green51PrivateMatchingMixing.block_plan_of_four
