import Green51GraphSubfamilyCounts
import Green51FlatCountMarkov
import Green51LogCountDeviations
import Green51CardinalMarkedSlices

/-! # A uniform two-sided bound for the logarithm of the flat count -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats Real
open scoped Classical

def largeError {d : ℕ} (n r k : ℕ) (t : ℝ) (D : Finset (Cube d)) : Prop :=
  t≤|logGap (graphMean n r k) (tally r D)|

noncomputable def errorCap (r : ℕ) (t : ℝ) :=
  2*(2:ℝ)^(r*(r+1))/exp t+4*((r:ℝ)*(2:ℝ)^(r*r)/(exp t)^(1/(r:ℝ)))

theorem ordered_low (n k : ℕ) {r : ℕ} (hr : 0< r) (t : ℝ) (ht : log 2≤ t) :
    trialProb (n+r) k (fun D => exp t≤ graphMean n r k ∧ (tally r D:ℝ)≤ graphMean n r k/2)≤
      4*((r:ℝ)*(2:ℝ)^(r*r)/(exp t)^(1/(r:ℝ))) := by
  let s := graphMean n r k
  by_cases h : exp t≤ s
  · have large : 1≤ s := (one_le_exp (le_trans (log_nonneg (by norm_num)) ht)).trans h
    have mono := rpow_le_rpow (exp_pos t).le h (by positivity : (0:ℝ)≤1/(r:ℝ))
    have frac := div_le_div_of_nonneg_left (show (0:ℝ)≤ r*2^(r*r) by positivity) (rpow_pos_of_pos (exp_pos t) _) mono
    have bound := (lower_fraction n k hr large).trans (mul_le_mul_of_nonneg_left frac (by norm_num : (0:ℝ)≤4))
    simpa only [trialProb,pop,h,true_and,s] using bound
  · have miss : ¬exp t≤ graphMean n r k := h
    simp [trialProb,miss] <;> positivity

theorem iid_deviation (n k : ℕ) {r : ℕ} (hr : 0< r) (t : ℝ) (ht : log 2≤ t) :
    trialProb (n+r) k (largeError n r k t)≤ errorCap r t := by
  let s := graphMean n r k
  let H := univ.filter fun a : Fin k → Cube (n+r) => exp t*max 1 s≤2*(tally r (univ.image a):ℝ)
  let L := univ.filter fun a : Fin k → Cube (n+r) => exp t≤ s ∧ (tally r (univ.image a):ℝ)≤ s/2
  let E := univ.filter fun a : Fin k → Cube (n+r) => largeError n r k t (univ.image a)
  have sub : E⊆H∪L := by
    intro a ha
    rcases deviation_split (Nat.cast_nonneg _) ht (mem_filter.mp ha).2 with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have cnt := (card_le_card sub).trans (card_union_le ..)
  have pos : 0≤ pop n r k := by unfold pop;positivity
  change (E.card:ℝ)/pop n r k≤_
  calc
    _ ≤ ((H.card:ℝ)+L.card)/pop n r k :=
      div_le_div_of_nonneg_right (by exact_mod_cast cnt) pos
    _ = _ := add_div ..
    _ ≤ _ := by
      apply add_le_add (upper_fraction n r k t)
      apply le_trans (le_of_eq ?_) (ordered_low n k hr t ht)
      unfold trialProb pop
      congr 2
      apply congrArg Finset.card
      ext a
      simp [L,s]

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.ordered_low
#print axioms Green51FlatMultiplicityLaw.iid_deviation
