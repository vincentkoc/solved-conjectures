import Green39PackingRootedTransfer
import Green39PuncturePointProbabilities
import Green39SquareSpacingBudget
import Green39CriticalDeletionDepth

/-! # The normalized cost of each separated hole in the critical spacing window -/

open Finset Filter Real Green39CompositionPolyaStep Green39MatchedGapAvoidance
open Green39HoleGapMarginal Green39SquareSpacingScales Green39TrimmedTupleBounds
open scoped Topology Classical Pointwise

namespace Green39PackedDeletionRate

noncomputable def F (k n w : ℕ) : ℝ := (tail k n w:ℝ)/(layer (Fin k) n).card

theorem normalized (p k w : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (positive : ∀ᶠ u in atTop, 0 < w u)
    (center : Tendsto (fun u => (w u:ℝ)/k u-log (k u)) atTop (𝓝 c)) :
    Tendsto (fun u => (k u:ℝ)*F (k u) (p u-k u) (w u)) atTop (𝓝 (exp (-c))) := by
  let r := fun u => decay (k u) (p u-k u)
  let W := fun u => (k u:ℝ)*r u^(w u)
  have limits := Green39CriticalDeletionDepth.scales p k w (fun _ => 0) grow sq positive center
    (β:=1) (by simp)
  have approx : Tendsto W atTop (𝓝 (exp (-c))) := limits.2.1
  have costs := Green39SquareSpacingBudget.cost p k w (fun _ => 0) grow sq positive center 1
  simp only [Nat.add_zero,one_mul] at costs
  have sz (k n : ℕ) : (layer (Fin k) n).card = tail k n 0 :=
    Green39PuncturePointProbabilities.size k n
  have small := approx.mul costs.2
  rw [mul_zero] at small
  have err : Tendsto (fun u => (k u:ℝ)*F (k u) (p u-k u) (w u)-W u) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
    filter_upwards [grow.eventually_ge_atTop 1,sq,costs.1] with u hk hsq room
    have fit : k u ≤ p u := by nlinarith [hsq.1]
    have raw := Green39UniformSpacingApproximation.for_tail hk (a:=w u) (v:=w u) (b:=w u)
      le_rfl le_rfl room
    rw [Nat.add_sub_of_le fit] at raw
    change |(tail _ _ _:ℝ)/_ - exp (-(exponent (p u) (k u) (w u)))| ≤
      exp (-(exponent (p u) (k u) (w u)))*_ at raw
    have rwexp : r u ^ (w u) = exp (-(exponent (p u) (k u) (w u))) := power fit _
    change ‖(k u:ℝ)*F _ _ _-((k u:ℝ)*r u^w u)‖ ≤ (k u:ℝ)*r u^w u*_
    rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),rwexp,F,sz,mul_assoc]
    exact mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg _)
  simpa only [zero_add,sub_add_cancel] using err.add approx


theorem half (k : ℕ → ℕ) (grow : Tendsto k atTop atTop) :
    Tendsto (fun u => ((k u/2:ℕ):ℝ)/(k u:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have small := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop kt
  have diff : Tendsto (fun u => 1/2-((k u/2:ℕ):ℝ)/(k u:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ small
    · filter_upwards [kt.eventually_gt_atTop 0] with u hu
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hu).mpr
      have h : 2*((k u/2:ℕ):ℝ) ≤ k u := by exact_mod_cast (show 2*(k u/2) ≤ k u by omega)
      linarith
    · filter_upwards [kt.eventually_gt_atTop 0] with u hu
      apply (le_div_iff₀ hu).mpr
      rw [sub_mul,div_mul_cancel₀ _ hu.ne']
      have h : (k u:ℝ) ≤ 2*((k u/2:ℕ):ℝ)+1 := by exact_mod_cast (show k u ≤ 2*(k u/2)+1 by omega)
      linarith
  simpa only [sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x:=(1/2:ℝ))).sub diff

noncomputable def cost (k n m s : ℕ) : ℝ :=
  ((k/2:ℕ):ℝ)*(F k n (m-1)-F k n (m-1+s))

theorem cost_limit (p k m s : ℕ → ℕ) {c a : ℝ} (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (size : ∀ᶠ u in atTop, 2 ≤ m u)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)) atTop (𝓝 c))
    (gap : Tendsto (fun u => (s u:ℝ)/k u) atTop (𝓝 a)) :
    Tendsto (fun u => cost (k u) (p u-k u) (m u) (s u)) atTop
      (𝓝 ((exp (-c)-exp (-(c+a)))/2)) := by
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have small := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop kt
  have base : Tendsto (fun u => ((m u-1:ℕ):ℝ)/k u-log (k u)) atTop (𝓝 c) := by
    have lim := center.sub small
    rw [sub_zero] at lim
    apply lim.congr'
    filter_upwards [size] with u hu
    push_cast [Nat.cast_sub (show 1 ≤ m u by omega)]
    ring
  have extra : Tendsto (fun u => ((m u-1+s u:ℕ):ℝ)/k u-log (k u)) atTop (𝓝 (c+a)) := by
    apply (base.add gap).congr
    intro u
    push_cast
    ring
  have pos₁ := size.mono fun u h => (show 0 < m u-1 by omega)
  have pos₂ := size.mono fun u h => (show 0 < m u-1+s u by omega)
  have lo := normalized p k (fun u => m u-1) grow sq pos₁ base
  have hi := normalized p k (fun u => m u-1+s u) grow sq pos₂ extra
  have res := (half k grow).mul (lo.sub hi)
  rw [show (1/2:ℝ)*(exp (-c)-exp (-(c+a))) = (exp (-c)-exp (-(c+a)))/2 by ring] at res
  apply res.congr'
  filter_upwards [kt.eventually_gt_atTop 0] with u hu
  unfold cost
  field_simp

#print axioms half
#print axioms cost_limit

#print axioms normalized

end Green39PackedDeletionRate
