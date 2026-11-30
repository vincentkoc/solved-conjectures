import Green51SubcriticalFlatPrecision
import Green51MarkedFlatWindow
import Green51PhysicalFlatMultiplicity

/-! # Relative error above and below the two finite cutoffs -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical

theorem trial_mono {d k : ℕ} {P Q : Finset (Cube d) → Prop} (le : ∀ D,P D → Q D) :
    trialProb d k P≤ trialProb d k Q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : (univ.filter (fun a : Fin k → Cube d => P (univ.image a)))⊆univ.filter (fun a => Q (univ.image a)) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,le _ (mem_filter.mp ha).2⟩
  exact_mod_cast card_le_card sub

theorem trial_le_one {d k : ℕ} (P : Finset (Cube d) → Prop) : trialProb d k P≤1 := by
  apply (div_le_one (by positivity)).mpr
  have cap := card_le_card (filter_subset (fun a : Fin k → Cube d => P (univ.image a)) univ)
  simpa [Cube,Fintype.card_fun,ZMod.card] using (Nat.cast_le (α:=ℝ)).mpr cap

theorem early_excess (n k t : ℕ) {r : ℕ} (hr : 0< r) (space : t≤⌊slope r*n⌋₊)
    (hk : k< lowerIndex n r t) : 1≤ graphMean n r k ∧ excess n r k≤ lowerLoss r t := by
  have b := (below_mean hr space).trans (mean_antitone n hr hk.le)
  have pos := Real.exp_pos ((t:ℝ)*(-Real.log (clear r)))
  refine ⟨(Real.one_le_exp (mul_nonneg (Nat.cast_nonneg t) (neg_nonneg.mpr (log_clear_neg hr).le))).trans b,?_⟩
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos pos (1/(r:ℝ)))
    (Real.rpow_le_rpow pos.le b (by positivity))

def bad {d : ℕ} (n r k : ℕ) (ε : ℝ) (D : Finset (Cube d)) :=
  0< tally r D ∧ inaccurate n r k ε D

theorem trial_three_ranges (n k t : ℕ) {r : ℕ} (hr : 0< r) (space : t≤⌊slope r*n⌋₊)
    {ε : ℝ} (ep : 0<ε) (P : Finset (Cube (n+r)) → Prop)
    (early : k< lowerIndex n r t → ∀ D,P D → inaccurate n r k ε D)
    (late : upperIndex n r t≤ k → ∀ D,P D → avoidsFlat r D) :
    trialProb (n+r) k P ≤ ((if k< upperIndex n r t then (1:ℝ) else 0)-
      (if k< lowerIndex n r t then (1:ℝ) else 0)) + lowerLoss r t/ε^2 + upperLoss r t := by
  have lpos : 0≤ lowerLoss r t/ε^2 := by unfold lowerLoss;positivity
  have hpos : 0≤ upperLoss r t := by unfold upperLoss;positivity
  have ord : lowerIndex n r t≤ upperIndex n r t := by unfold lowerIndex upperIndex;omega
  by_cases l : k< lowerIndex n r t
  · have h := early_excess n k t hr space l
    have err := (trial_mono (k:=k) (d:=n+r) (P:=P) (Q:=inaccurate n r k ε) (early l)).trans (relative_tail n k hr h.1 ep)
    rw [if_pos (l.trans_le ord),if_pos l,sub_self,zero_add]
    exact (err.trans (div_le_div_of_nonneg_right h.2 (sq_nonneg ε))).trans (le_add_of_nonneg_right hpos)
  · rw [if_neg l,sub_zero]
    by_cases u : k< upperIndex n r t
    · rw [if_pos u]
      have unit := trial_le_one (k:=k) P
      linarith
    · rw [if_neg u,zero_add]
      have b := (mean_antitone n hr (Nat.le_of_not_gt u)).trans (above_mean n t hr)
      have small := trial_mono (k:=k) (P:=P) (Q:=avoidsFlat r) (late (Nat.le_of_not_gt u))
      change trialProb (n+r) k P ≤ iid n r k at small
      have bound := small.trans (iid_upper n r k)
      have h : (2:ℝ)^(r*(r+1))*graphMean n r k≤ upperLoss r t := mul_le_mul_of_nonneg_left b (by positivity)
      linarith

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.trial_mono
#print axioms Green51AffineCountConcentration.trial_le_one
#print axioms Green51AffineCountConcentration.early_excess
#print axioms Green51AffineCountConcentration.trial_three_ranges
