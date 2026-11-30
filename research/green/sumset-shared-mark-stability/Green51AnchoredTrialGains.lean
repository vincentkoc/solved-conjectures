import Green51AnchoredProbeBudget

/-! # Expected gains for deterministic and cyclic matching plans -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51MatchingParityExtremum Green51PrivateMatchingMixing Green51SharedMarkStability
open scoped BigOperators
namespace Green51MatchingCycleProbes

variable {β : Type*} [DecidableEq β]

theorem anchored_gain (P : Finset β) (A : Edge → Finset β) (sub : ∀ e,A e⊆P) (v : Plan) (ok : Admissible A v) :
    5*gain A v+3-(P.card:ℚ) ≤ 6*trialGain A (.anchored v) := by
  let F (M : Finset Edge) : ℚ := (M.card:ℚ)-((bits A M).card:ℚ)
  have point (i : Fin 5) : F (alternatives (.anchored v) i.succ)=gain A v := local_difference ok i
  have avg : 6*trialGain A (.anchored v)=F (matching 0)+5*gain A v := by
    unfold trialGain
    rw [Fintype.expect_eq_sum_div_card]
    change 6*((∑ j : Fin 6,F (alternatives (.anchored v) j))/6)=_
    rw [Fin.sum_univ_succ]
    simp only [point,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change 6*((F (matching 0)+5*gain A v)/6)=_
    ring
  have sz : ((bits A (matching 0)).card:ℚ)≤(P.card:ℚ) := by
    exact_mod_cast card_le_card ((bits_subset A (matching 0)).trans (biUnion_subset.mpr (fun e _ => sub e)))
  rw [avg]
  simp only [F,(factors 0).1,Nat.cast_ofNat]
  linarith

theorem focused_card {A : Edge → Finset β} (v : Plan) (ok : Admissible A v) :
    ((focusSet (.anchored v)).card:ℚ)=2*active v := by
  cases v with
  | fixed M => simp [focusSet,active]
  | cycle w => simp only [focusSet,active,card_pair (ok.1 0).1,Nat.cast_ofNat,mul_one]

theorem fixed_sound {A : Edge → Finset β} (v : Plan) (ok : Admissible A v) :
    Sound (.anchored v) ∧ bits A (focusSet (.anchored v))=∅ := by
  cases v with
  | fixed M => exact ⟨ok,by simp [focusSet,bits]⟩
  | cycle w => exact ⟨ok.1,ok.2 0⟩

theorem triple_usable (P : Finset β) (A : Edge → Finset β) (sub : ∀ e,A e⊆P) (h : Good P A) :
    ∃ u : Fin 20, Sound (.triple u) ∧ bits A (focusSet (.triple u))=∅ ∧
      1≤ trialGain A (.triple u) ∧ (focusSet (.triple u)).card=1 := by
  obtain ⟨m,fit⟩ := choose_mode P A
  cases m with
  | none => exact (fit h).elim
  | some u =>
    refine ⟨u,trivial,probe_clear P A sub fit,?_,card_singleton _⟩
    have gain := expected_gain P A sub fit
    simp only [goodWeight,if_pos h,h.1,Nat.cast_ofNat] at gain
    change 3-(3:ℚ)+1≤ trialGain A (.triple u) at gain
    linarith

end Green51MatchingCycleProbes

#print axioms Green51MatchingCycleProbes.anchored_gain
#print axioms Green51MatchingCycleProbes.focused_card
#print axioms Green51MatchingCycleProbes.fixed_sound
#print axioms Green51MatchingCycleProbes.triple_usable
