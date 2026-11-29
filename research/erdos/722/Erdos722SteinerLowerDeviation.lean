import Erdos722TwoSidedDesignPacking
import Erdos722CarrierSupportedOverlap

/-! Optimize the one-sided exponential moment uniformly over ambient Steiner targets. -/
namespace Erdos722.BlockRefinements.Model
open Finset Equiv Real
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

def fullMean : ℝ := ((M.master.card:ℝ)*M.pattern.card)/((m-t).choose (k-t):ℝ)

def momentRatio : ℝ := 1+(M.pattern.card:ℝ)/((m-k-t).choose (k-t):ℝ)

theorem full_lower_tail [Fintype V] {T : Finset (Finset V)} (target : T.IsBlockDesign t k)
    (km : k≤m) (fresh : 0<(m-k-t).choose (k-t)) {ε : ℝ} (ep : 0≤ε)
    (W : Finset M.Word) (small : ∀ w∈W,((M.blocks w∩T).card:ℝ)≤M.supportMean T-ε*M.fullMean) :
    (W.card:ℝ)≤Fintype.card M.Word*exp (-(ε^2)*(M.fullMean/(4*M.momentRatio))) := by
  have pos : 0<M.momentRatio := by unfold momentRatio;positivity
  let s := ε/(2*M.momentRatio)
  have sign : 0≤s := div_nonneg ep (by positivity)
  have raw := M.supported_lower_tail (design_uniqueThrough target) km fresh sign W small
  have sub : M.supportMean T≤M.fullMean := by
    unfold supportMean fullMean
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [←Nat.cast_mul,←M.ordinary_size target]
    exact Nat.cast_le.mpr (card_le_card inter_subset_right)
  have rhs := mul_le_mul_of_nonneg_left sub (mul_nonneg (sq_nonneg s) pos.le)
  apply raw.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply exp_le_exp.mpr
  change -s*(ε*M.fullMean)+s^2*M.momentRatio*M.supportMean T≤_
  apply (add_le_add_right rhs _).trans_eq
  dsimp only [s]
  field_simp
  ring

#print axioms fullMean
#print axioms momentRatio
#print axioms full_lower_tail
end
end Erdos722.BlockRefinements.Model