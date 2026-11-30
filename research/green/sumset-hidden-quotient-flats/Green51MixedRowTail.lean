import Green51SamplingCarrierSupport

/-! # An averaged bound for large conditional query distance on each omission slice -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw Green51AffineCountConcentration Green51HiddenFlatSampling
open scoped Classical

theorem early_trials (b k h : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean b r k)
    {δ : ℝ} (dp : 0<δ) (dl : δ≤1) :
    trialProb (b+h+r) k (fun D => ¬quiet r h δ D)≤ excess b r k/(δ/2)^2 := by
  let n := b+h
  let P := fun a : Fin k → Cube (n+r) => ¬quiet r h δ (univ.image a)
  let g : (Fin k → Cube (n+r)) → (Fin h → Cube (n+r)) → ℝ := normalizedRow r
  let s := fun a => squareError (g a)
  have sp (a) : 0≤ s a := by dsimp [s,squareError];positivity
  have each (a) (bad : P a) : (δ/2)^2≤ s a := by
    by_contra! small
    have e := small_row_error (g a) dp dl small
    have avg : average (g a)=(tally r (univ.image a):ℝ)/fullMean n r k := row_average hr a
    have num := (div_pos_iff_of_pos_right (order_positive n k hr)).mp (avg ▸ e.1)
    exact bad ⟨by exact_mod_cast num,(row_distance (h:=h) hr a ▸ e.2).le⟩
  have bound := event_cost P s sp _ each
  change _≤∑ a : Fin k → Cube (n+r),squareError (g a) at bound
  rw [section_energy] at bound
  have count : (Fintype.card (Fin h → Cube (n+r)):ℝ)=pop n r h := by simp [Cube,pop,Fintype.card_fun,ZMod.card]
  rw [count] at bound
  have pp : 0< pop n r h := by unfold pop;positivity
  have e := bound.trans (div_le_div_of_nonneg_right (total_mixed_variance b k h hr large) pp.le)
  have eqp : trialProb (b+h+r) k (fun D => ¬quiet r h δ D)=((univ.filter P).card:ℝ)/pop n r k := by
    unfold trialProb
    apply congrArg₂ (fun u v : ℝ => u/v) _ rfl
    apply congrArg (Nat.cast : ℕ → ℝ)
    apply congrArg Finset.card
    ext a
    simp only [mem_filter,mem_univ,true_and,P]
  rw [eqp]
  apply (div_le_div_iff₀ (by unfold pop;positivity) (sq_pos_of_pos (half_pos dp))).mpr
  apply e.trans_eq
  unfold population
  field_simp [pp.ne']
  <;>ring

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.early_trials
