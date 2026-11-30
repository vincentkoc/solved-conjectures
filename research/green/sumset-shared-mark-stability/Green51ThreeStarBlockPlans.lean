import Green51PrivateBlockPlans
import Green51FullMatchingStars

/-! # Selecting a matching subject to private-star and penalty terms -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency Green51MatchingDeficits
open Green51MatchingParityExtremum Green51PrivateMatchingMixing
open scoped BigOperators Classical
namespace Green51SharedMarkStability

variable {β : Type*} [DecidableEq β]
def Good (P : Finset β) (Q : Edge → Finset β) : Prop :=
  P.card=3 ∧ ∀ z∈P,FullStar (edgeMarks Q z)
noncomputable def goodWeight (P : Finset β) (Q : Edge → Finset β) : ℚ := if Good P Q then 1 else 0

theorem three_star_gap (P : Finset β) (Q : Edge → Finset β) (hp : P.card=3) :
    7 ≤ 245/2*(∑ z∈P,penalty (edgeMarks Q z))+7*goodWeight P Q := by
  classical
  by_cases h : Good P Q
  · have pos := sum_nonneg (s:=P) (fun z _ => penalty_nonneg (edgeMarks Q z))
    rw [goodWeight,if_pos h]
    linarith
  · have no : ¬∀ z∈P,FullStar (edgeMarks Q z) := fun k => h ⟨hp,k⟩
    push_neg at no
    obtain ⟨z,hz,bad⟩ := no
    have one := single_le_sum (f:=fun w => penalty (edgeMarks Q w)) (fun w _ => penalty_nonneg _) hz
    rw [goodWeight,if_neg h]
    linarith [strict_penalty _ bad]

theorem selected_block_bound (P : Finset β) (Q : Edge → Finset β) (sub : ∀ e,Q e⊆P)
    (four : P.card=4 → (∀ M,IsMatching M → M.card≤(bits Q M).card) →
      44/245 ≤ ∑ z∈P,penalty (edgeMarks Q z)) :
    ∃ v : Plan, Admissible Q v ∧ 114 ≤ 38*(gain Q v+active v/2)+23*(P.card:ℚ)+
      245/2*(∑ z∈P,penalty (edgeMarks Q z))+7*goodWeight P Q := by
  classical
  let u : ℚ := ∑ z∈P,penalty (edgeMarks Q z)
  have pos : 0≤ u := sum_nonneg (fun _ _ => penalty_nonneg _)
  have gp : 0≤ goodWeight P Q := by unfold goodWeight;split <;> norm_num
  change ∃ v : Plan, Admissible Q v ∧ 114 ≤ _+245/2*u+7*goodWeight P Q
  have hold (M : Finset Edge) (hm : IsMatching M)
      (h : 114≤38*((M.card:ℚ)-((bits Q M).card:ℚ))+23*(P.card:ℚ)+245/2*u+7*goodWeight P Q) :
      ∃ v : Plan, Admissible Q v ∧ 114 ≤ 38*(gain Q v+active v/2)+23*(P.card:ℚ)+245/2*u+7*goodWeight P Q := by
    refine ⟨.fixed M,hm,?_⟩
    simpa only [gain,active,select,zero_div,add_zero] using h
  by_cases zero : P.card=0
  · have incl := card_le_card ((bits_subset Q (factor 0)).trans (biUnion_subset.mpr (fun e _ => sub e)))
    apply hold _ (factor_eq 0).2
    rw [show (bits Q (factor 0)).card=0 by omega,(factor_eq 0).1,zero]
    push_cast
    linarith
  by_cases one : P.card=1
  · rcases one_private_choice P one Q sub with ⟨M,hm,sz,clear⟩|⟨w,ok,clear⟩
    · apply hold M hm
      simp only [one,sz,clear,card_empty,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
      linarith
    · refine ⟨.cycle w,⟨ok,clear⟩,?_⟩
      simp only [gain,select,active,card_pair (ok 0).1,clear,card_empty,Nat.cast_zero,sub_zero,one,Nat.cast_one,Nat.cast_ofNat]
      linarith
  by_cases two : P.card=2
  · obtain ⟨M,hm,h⟩ := two_coordinate_loss P two Q sub
    apply hold M hm
    have dr : ((bits Q M).card:ℚ)+2≤(M.card:ℚ) := by exact_mod_cast h
    rw [two]
    push_cast
    linarith
  by_cases three : P.card=3
  · obtain ⟨M,hm,h⟩ := private_deficit P Q three.le sub
    apply hold M hm
    have dr : ((bits Q M).card:ℚ)+1≤(M.card:ℚ) := by exact_mod_cast (show (bits Q M).card+1≤ M.card by omega)
    have extra : 7≤245/2*u+7*goodWeight P Q := three_star_gap P Q three
    rw [three]
    push_cast
    linarith
  by_cases fourN : P.card=4
  · by_cases expand : ∀ M,IsMatching M → M.card≤(bits Q M).card
    · apply hold ∅ (by simp [IsMatching])
      have loss : 44/245≤ u := four fourN expand
      simp only [bits,fold_empty,card_empty,Nat.cast_zero,fourN,Nat.cast_ofNat,sub_zero]
      linarith
    · push_neg at expand
      obtain ⟨M,hm,h⟩ := expand
      apply hold M hm
      have dr : ((bits Q M).card:ℚ)+1≤(M.card:ℚ) := by exact_mod_cast (show (bits Q M).card+1≤ M.card by omega)
      rw [fourN]
      push_cast
      linarith
  · apply hold ∅ (by simp [IsMatching])
    have big : (5:ℚ)≤(P.card:ℚ) := by exact_mod_cast (show 5≤ P.card by omega)
    simp only [bits,fold_empty,card_empty,Nat.cast_zero,sub_zero]
    linarith

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.three_star_gap
#print axioms Green51SharedMarkStability.selected_block_bound
