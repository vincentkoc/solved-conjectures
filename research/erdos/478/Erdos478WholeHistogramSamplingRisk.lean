import Erdos478SharedMultiplicityReadouts
import Erdos478TruncatedMultiplicityDistances

/-! A single read estimates the entire finite-population histogram in
absolute-sum error. Normalization uses the full alphabet, including absent labels. -/
namespace Erdos478.MultiplicitySamples
open Finset BinomialReadout ThinnedImages
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def gridGain (R : ℕ) (e : ℝ) :=
  ∑ j∈range (R+1),amplification j (depth e j)

theorem amplification_nonneg (j M : ℕ) : 0≤amplification j M := sum_nonneg fun _ _ ↦ abs_nonneg _

theorem gain_bound {R j : ℕ} (hj : j≤R) (e : ℝ) : amplification j (depth e j)≤gridGain R e :=
  single_le_sum (fun i _ ↦ amplification_nonneg i (depth e i)) (mem_range.mpr (by omega))

noncomputable def errorBudget (R : ℕ) (e : ℝ) (m : ℕ) :=
  ((R:ℝ)+1)*(gridGain R e*tolerance m+e)+1/((R:ℝ)+1)

noncomputable def readsLoss (V : Finset α) (Y : Finset β) (f : α → β) (s : ℝ)
    (k R : ℕ) (e : ℝ) (J : Finset α) :=
  histogramLoss V Y f R (fun j ↦ sampledCell Y f s k j (depth e j) J)

theorem full_histogram_risk (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y) (size : V.card≤Y.card)
    (R : ℕ) {e : ℝ} (ep : 0<e) {m k : ℕ} (mp : 0<m) (fit : 2*m≤k) {s : ℝ} (floorRate : rate k m≤s) (small : s≤1/4) :
    chance V s (fun J ↦ (Y.card:ℝ)*errorBudget R e m<readsLoss V Y f s k R e J)≤
      (requiredNodes (range (R+1)) (depth e)).card*(2*Real.exp (-(V.card:ℝ)/(threshold k))) := by
  let U := range (R+1)
  have sp := (rate_range mp fit).1.trans_le floorRate
  apply (chance_mono V sp.le (by linarith) ?_).trans (cell_family_risk V Y f covers U ep mp fit floorRate small)
  intro J _ bad
  by_contra! good
  have vy : (V.card:ℝ)≤Y.card := by exact_mod_cast size
  have tn : 0≤tolerance m := by unfold tolerance;positivity
  have low (j : ℕ) (hj : j≤R) :
      |sampledCell Y f s k j (depth e j) J-(multiplicity V Y f j:ℝ)|≤
      (Y.card:ℝ)*(gridGain R e*tolerance m+e) := by
    apply (good j (mem_range.mpr (by omega))).trans
    have one := mul_le_mul (gain_bound hj e) (mul_le_mul_of_nonneg_right vy tn)
      (mul_nonneg (Nat.cast_nonneg _) tn) ((amplification_nonneg j _).trans (gain_bound hj e))
    nlinarith only [one]
  have h := histogram_budget V Y f covers R _ _ low
  have tail := div_le_div_of_nonneg_right vy (show 0≤(R:ℝ)+1 by positivity)
  apply (not_lt_of_ge (h.trans ?_)) bad
  unfold errorBudget
  calc
    _ ≤ ((R:ℝ)+1)*((Y.card:ℝ)*(gridGain R e*tolerance m+e))+Y.card/((R:ℝ)+1) := add_le_add le_rfl tail
    _ = _ := by ring

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.gridGain
#print axioms Erdos478.MultiplicitySamples.amplification_nonneg
#print axioms Erdos478.MultiplicitySamples.gain_bound
#print axioms Erdos478.MultiplicitySamples.errorBudget
#print axioms Erdos478.MultiplicitySamples.readsLoss
#print axioms Erdos478.MultiplicitySamples.full_histogram_risk
