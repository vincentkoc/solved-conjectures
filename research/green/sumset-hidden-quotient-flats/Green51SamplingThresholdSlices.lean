import Green51MixedRowTail
import Green51RelativeFlatSlices
import Green51CardinalMarkedMixtures

/-! # The probability of indistinguishable query rows between two vacancy cutoffs -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51AffineCountConcentration Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green39WeightedSubsetAverage
open scoped Classical

theorem trial_partition {d k : ℕ} (P : Finset (Cube d) → Prop) :
    trialProb d k P+trialProb d k (fun D => ¬P D)=1 := by
  let f := fun a : Fin k → Cube d => P (univ.image a)
  have eq := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s:=univ) f)
  push_cast at eq
  have neg : trialProb d k (fun D => ¬P D)=((univ.filter (fun a => ¬f a)).card:ℝ)/((2:ℝ)^d)^k := by
    unfold trialProb
    apply congrArg₂ (fun u v : ℝ => u/v) _ rfl
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    ext a
    simp only [mem_filter,mem_univ,true_and,f]
  rw [neg]
  unfold trialProb
  rw [←add_div,eq]
  simp [Cube,Fintype.card_fun,ZMod.card]

theorem quiet_mixture (b h s : ℕ) {r : ℕ} (hr : 0< r) (space : s≤⌊slope r*b⌋₊)
    {δ q : ℝ} (dp : 0<δ) (dl : δ<1) (lo : 0≤ q) (hi : q≤1) :
    let T := (univ : Finset (Cube (b+h+r))).erase 0
    let m := (T.card:ℝ)*q
    let e := (m*(1-q)+m^2)/(2:ℝ)^(b+h+r)
    prob q T (fun D => D.card< lowerIndex b r s)-lowerLoss r s/(δ/2)^2-e≤ prob q T (quiet r h δ) ∧
      prob q T (quiet r h δ)≤ prob q T (fun D => D.card< upperIndex b r s)+upperLoss r s/(1-δ)+e := by
  intro T m e
  let f := fun D : Finset (Cube (b+h+r)) => trialProb (b+h+r) D.card (quiet r h δ)
  let L := lowerLoss r s/(δ/2)^2
  let U := upperLoss r s/(1-δ)
  have lp : 0≤ L := by dsimp [L,lowerLoss];positivity
  have up : 0≤ U := by dsimp [U,upperLoss];positivity
  have lower : prob q T (fun D => D.card< lowerIndex b r s)≤ expect q T (fun D => f D+L) := by
    apply avg_mono lo (sub_nonneg.mpr hi)
    intro D _
    by_cases hk : D.card< lowerIndex b r s
    · rw [if_pos hk]
      obtain ⟨large,gap⟩ := early_excess b D.card s hr space hk
      have a := (early_trials b D.card h hr large dp dl.le).trans (div_le_div_of_nonneg_right gap (sq_nonneg (δ/2)))
      have z := trial_partition (k:=D.card) (quiet (d:=b+h+r) r h δ)
      change 1≤ trialProb (b+h+r) D.card (quiet r h δ)+lowerLoss r s/(δ/2)^2
      linarith
    · rw [if_neg hk]
      exact add_nonneg (by dsimp [f,trialProb];positivity) lp
  have upper : expect q T f≤ expect q T (fun D => (if D.card< upperIndex b r s then (1:ℝ) else 0)+U) := by
    apply avg_mono lo (sub_nonneg.mpr hi)
    intro D _
    by_cases hk : D.card< upperIndex b r s
    · rw [if_pos hk]
      exact (trial_le_one _).trans (le_add_of_nonneg_right up)
    · rw [if_neg hk,zero_add]
      have le := (mean_antitone b hr (Nat.le_of_not_gt hk)).trans (above_mean b s hr)
      exact (late_trials b r D.card h dl).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left le (by positivity)) (sub_nonneg.mpr dl.le))
  rw [expect_add,expect_const] at lower upper
  have same : expect q T (fun D => if D.card< upperIndex b r s then (1:ℝ) else 0)=prob q T (fun D => D.card< upperIndex b r s) := by
    apply expect_congr_on
    intro D _
    by_cases c : D.card< upperIndex b r s <;> simp [c]
  rw [same] at upper
  have err : |prob q T (quiet r h δ)-expect q T f|≤ e := marked_mixture (b+h+r) (fun _ => quiet r h δ) lo hi
  exact ⟨by dsimp only [L] at lower;linarith [(abs_le.mp err).1],
    by dsimp only [U] at upper;linarith [(abs_le.mp err).2]⟩

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.trial_partition
#print axioms Green51HiddenQuotientExperiments.quiet_mixture
