import Green39PuncturePointProbabilities
import Green39SpacingTailSparsity

/-! # Limiting point masses of the raw singly punctured cyclic gap count -/

open Finset Filter Real Green39TrimmedTupleBounds Green39ScaledGapMoments
open Green39PuncturePoissonScaling Green39UniformSpacingApproximation
open Green39PuncturePointProbabilities Green39SpacingTailSparsity Green51BalancedOmissions
open scoped Topology

namespace Green39CriticalPunctureProfile

theorem raw_points (k n m t : ℕ → ℕ) {lam β : ℝ} (grow : Tendsto k atTop atTop)
    (inside : ∀ᶠ u in atTop, t u < m u)
    (room : ∀ j : ℕ, ∀ᶠ u in atTop, (j+2)*(m u+t u) < n u)
    (base : Tendsto (fun u => decay (k u) (n u)) atTop (𝓝 1))
    (full : Tendsto (fun u => (k u:ℝ)*decay (k u) (n u)^(m u)) atTop (𝓝 lam))
    (depth : Tendsto (fun u => decay (k u) (n u)^(t u)) atTop (𝓝 β))
    (far : Tendsto (fun u => decay (k u) (n u)^(m u-t u-1)) atTop (𝓝 0))
    (pen : ∀ j : ℕ, Tendsto (fun u => penalty (k u+n u-1) (k u-1) (j*(m u+t u))) atTop (𝓝 0))
    (b : ℕ) :
    Tendsto (fun u => frequency (samples (Fin (k u)) (n u)) (fun f =>
        (keys (finRotate (k u)) (m u) (t u) f).card=b)) atTop
      (𝓝 ((lam*(2-β))^b/b.factorial*exp (-(lam*(2-β))))) := by
  let P := fun u => frequency (samples (Fin (k u)) (n u))
    (fun f => (keys (finRotate (k u)) (m u) (t u) f).card=b)
  let Q := fun u => event_mean (fun f : profiles (k u) (n u) => marked (k u) (n u) (m u) (t u) f=b)
  have conv := trimmed k n m t (moments k n m t grow inside room base full depth far pen) b
  have edge := (key_limit k n m t (inside.mono fun u h => by omega) base full depth).1
  have upper := (edge.const_mul 4).mul far
  rw [mul_zero] at upper
  have small : Tendsto (fun u => |P u-Q u|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun u => abs_nonneg _) _ upper
    filter_upwards [grow.eventually_ge_atTop 3,inside,room 1] with u ku hm fit
    have kp : 0<k u := by omega
    obtain ⟨one,two⟩ := rotations ku
    have first := Green39PuncturePointProbabilities.raw_error (k u) (n u) (m u) (t u) ku one two hm b
    have second := count_touch (j:=1) kp hm fit
    apply first.trans
    simpa only [Nat.choose_one_right,Nat.cast_one,Nat.sub_self,pow_zero,pow_one,one_mul,mul_one,mul_div_assoc] using second
  have delta : Tendsto (fun u => P u-Q u) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr small
  simpa only [P,Q,zero_add,sub_add_cancel] using delta.add conv

#print axioms raw_points

end Green39CriticalPunctureProfile
