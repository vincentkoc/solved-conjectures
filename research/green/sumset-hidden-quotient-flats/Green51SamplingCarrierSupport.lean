import Green51QuenchedFlatSampling
import Green51SamplingRowInequalities
import Green51CardinalMarkedSlices

/-! # Counting the query labels a surviving carrier can support -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw Green51AffineCountConcentration Green51HiddenFlatSampling
open scoped Classical

noncomputable def quiet {d : ℕ} (r h : ℕ) (δ : ℝ) (D : Finset (Cube d)) : Prop :=
  0< tally r D ∧ tv r h D≤δ

theorem support_bound {n r : ℕ} (h : ℕ) (D : Finset (Cube (n+r))) (pos : 0< tally r D) :
    1-(tally r D:ℝ)*(inside r)^h≤ tv r h D := by
  let c := fun z : Fin h → Cube (n+r) => (hits (survivors r D) z).card
  have ip : 0<(inside r)^h := by unfold inside;positivity
  have tp : 0<(tally r D:ℝ) := by exact_mod_cast pos
  have count : (Fintype.card (Fin h → Cube (n+r)):ℝ)=pop n r h := by simp [Cube,pop,Fintype.card_fun,ZMod.card]
  have sc : (∑ z : Fin h → Cube (n+r),(c z:ℝ))=(Fintype.card (Fin h → Cube (n+r)):ℝ)*((tally r D:ℝ)*(inside r)^h) := by
    rw [count,show _*(_*(inside r)^h)=(tally r D:ℝ)*(pop n r h*(inside r)^h) by ring,inside_mass]
    exact row_sum D
  have lb := integer_density_support c (mul_pos tp ip) sc
  change _≤ variation (fun z : Fin h → Cube (n+r) => (c z:ℝ)/((inside r)^h*(tally r D:ℝ)))
  rwa [mul_comm ((inside r)^h)]

theorem late_trials (b r k h : ℕ) {δ : ℝ} (small : δ<1) :
    trialProb (b+h+r) k (quiet r h δ)≤(2:ℝ)^(r*(r+1))*graphMean b r k/(1-δ) := by
  let P := fun a : Fin k → Cube (b+h+r) => quiet r h δ (univ.image a)
  let f := fun a : Fin k → Cube (b+h+r) => (tally r (univ.image a):ℝ)*(inside r)^h
  have ip : 0≤(inside r)^h := by unfold inside;positivity
  have bound := event_cost P f (fun _ => mul_nonneg (Nat.cast_nonneg _) ip) (1-δ) (fun a (ha : P a) => by
    have low := (support_bound h (univ.image a) ha.1).trans ha.2
    dsimp only [f];linarith)
  change _≤∑ a : Fin k → Cube (b+h+r),(tally r (univ.image a):ℝ)*(inside r)^h at bound
  rw [←sum_mul] at bound
  have upper := bound.trans (mul_le_mul_of_nonneg_right (first_upper (b+h) r k) ip)
  have reduce : graphMean (b+h) r k*(inside r)^h=graphMean b r k := by
    calc
      _ = family (b+h) r*weight r k h := by unfold family graphMean weight;ring
      _ = _ := reduced_mean b r k h
  change ((univ.filter P).card:ℝ)/pop (b+h) r k≤_
  apply (div_le_div_iff₀ (by unfold pop;positivity) (sub_pos.mpr small)).mpr
  apply upper.trans_eq
  rw [←reduce]
  ring

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.support_bound
#print axioms Green51HiddenQuotientExperiments.late_trials
