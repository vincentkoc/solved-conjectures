import Green51AnchoredTrialGains
import Green51ThreeStarBlockPlans

/-! # Local matching and probe choices by the number of private coordinates -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency Green51MatchingDeficits
open Green51MatchingParityExtremum Green51PrivateMatchingMixing Green51SharedMarkStability
open scoped BigOperators Classical
namespace Green51MatchingCycleProbes

variable {β : Type*} [DecidableEq β]

theorem nongood_plan (P : Finset β) (A : Edge → Finset β) (sub : ∀ e,A e⊆P) (no : ¬Good P A)
    (four : P.card=4 → (∀ M,IsMatching M → M.card≤(bits A M).card) → 8/49≤∑ z∈P,penalty (edgeMarks A z)) :
    ∃ v : Plan,Admissible A v ∧ 48≤16*gain A v+15/2*active v+10*(P.card:ℚ)+49*(∑ z∈P,penalty (edgeMarks A z)) := by
  let u : ℚ := ∑ z∈P,penalty (edgeMarks A z)
  have pos : 0≤ u := sum_nonneg (fun _ _ => penalty_nonneg _)
  change ∃ v : Plan,Admissible A v ∧ 48≤16*gain A v+15/2*active v+10*(P.card:ℚ)+49*u
  have fixed (M : Finset Edge) (hm : IsMatching M)
      (bd : 48≤16*((M.card:ℚ)-((bits A M).card:ℚ))+10*(P.card:ℚ)+49*u) :
      ∃ v : Plan,Admissible A v ∧ 48≤16*gain A v+15/2*active v+10*(P.card:ℚ)+49*u := by
    exact ⟨.fixed M,hm,by simpa only [gain,select,active,mul_zero,add_zero] using bd⟩
  by_cases zero : P.card=0
  · apply fixed (factor 0) (factor_eq 0).2
    have inc := card_le_card ((bits_subset A (factor 0)).trans (biUnion_subset.mpr (fun e _ => sub e)))
    rw [show (bits A (factor 0)).card=0 by omega,(factor_eq 0).1,zero]
    push_cast
    linarith
  by_cases one : P.card=1
  · rcases one_private_choice P one A sub with ⟨M,hm,sz,clear⟩|⟨w,ok,clear⟩
    · apply fixed M hm
      simp only [one,sz,clear,card_empty,Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one]
      linarith
    · refine ⟨.cycle w,⟨ok,clear⟩,?_⟩
      simp only [gain,select,active,card_pair (ok 0).1,clear,card_empty,Nat.cast_zero,Nat.cast_ofNat,one,Nat.cast_one]
      linarith
  by_cases two : P.card=2
  · obtain ⟨M,hm,h⟩ := two_coordinate_loss P two A sub
    apply fixed M hm
    have delta : ((bits A M).card:ℚ)+2≤(M.card:ℚ) := by exact_mod_cast h
    rw [two]
    push_cast
    linarith
  by_cases three : P.card=3
  · obtain ⟨M,hm,h⟩ := private_deficit P A three.le sub
    apply fixed M hm
    have delta : ((bits A M).card:ℚ)+1≤(M.card:ℚ) := by exact_mod_cast (show (bits A M).card+1≤ M.card by omega)
    have more : 7≤245/2*u+7*goodWeight P A := three_star_gap P A three
    rw [goodWeight,if_neg no] at more
    rw [three]
    push_cast
    linarith
  by_cases fourN : P.card=4
  · by_cases exp : ∀ M,IsMatching M → M.card≤(bits A M).card
    · apply fixed ∅ (by simp [IsMatching])
      have loss : 8/49≤ u := four fourN exp
      simp only [fourN,bits,fold_empty,card_empty,Nat.cast_zero,Nat.cast_ofNat]
      linarith
    · push_neg at exp
      obtain ⟨M,hm,h⟩ := exp
      apply fixed M hm
      have delta : ((bits A M).card:ℚ)+1≤(M.card:ℚ) := by exact_mod_cast (show (bits A M).card+1≤ M.card by omega)
      rw [fourN]
      push_cast
      linarith
  · apply fixed ∅ (by simp [IsMatching])
    have big : (5:ℚ)≤(P.card:ℚ) := by exact_mod_cast (show 5≤ P.card by omega)
    simp only [bits,fold_empty,card_empty,Nat.cast_zero]
    linarith

theorem simultaneous_plan (P : Finset β) (A : Edge → Finset β) (sub : ∀ e,A e⊆P)
    (four : P.card=4 → (∀ M,IsMatching M → M.card≤(bits A M).card) → 8/49≤∑ z∈P,penalty (edgeMarks A z)) :
    ∃ (v : Plan) (m : Test),Admissible A v ∧ Sound m ∧ bits A (focusSet m)=∅ ∧
      51≤11*(gain A v+active v/2)+11*(P.card:ℚ)+49*(∑ z∈P,penalty (edgeMarks A z))+
        6*trialGain A m+((focusSet m).card:ℚ) := by
  by_cases good : Good P A
  · obtain ⟨M,ok,loss⟩ := private_deficit P A good.1.le sub
    obtain ⟨u,sound,clear,gainU,size⟩ := triple_usable P A sub good
    have delta : ((bits A M).card:ℚ)+1≤(M.card:ℚ) := by exact_mod_cast (show (bits A M).card+1≤ M.card by omega)
    have pos := sum_nonneg (s:=P) (fun z _ => penalty_nonneg (edgeMarks A z))
    refine ⟨.fixed M,.triple u,ok,sound,clear,?_⟩
    simp only [good.1,gain,select,active,size,Nat.cast_ofNat,Nat.cast_one]
    linarith
  · obtain ⟨v,ok,lower⟩ := nongood_plan P A sub good four
    obtain ⟨sound,clear⟩ := fixed_sound v ok
    refine ⟨v,.anchored v,ok,sound,clear,?_⟩
    rw [focused_card v ok]
    linarith [anchored_gain P A sub v ok]

end Green51MatchingCycleProbes

#print axioms Green51MatchingCycleProbes.nongood_plan
#print axioms Green51MatchingCycleProbes.simultaneous_plan
