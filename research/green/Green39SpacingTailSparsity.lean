import Green39PuncturePoissonScaling

/-! # All limiting binomial moments for a puncture at varying depth -/

open Filter Real Finset Green39TrimmedTupleBounds Green39LocalObstructionMoments
open Green39ScaledGapMoments Green39UniformSpacingApproximation Green39PuncturePoissonScaling
open scoped Topology

namespace Green39SpacingTailSparsity

theorem moments (k n m t : ℕ → ℕ) {lam β : ℝ} (grow : Tendsto k atTop atTop)
    (inside : ∀ᶠ u in atTop, t u < m u)
    (room : ∀ j : ℕ, ∀ᶠ u in atTop, (j+2)*(m u+t u) < n u)
    (base : Tendsto (fun u => decay (k u) (n u)) atTop (𝓝 1))
    (full : Tendsto (fun u => (k u:ℝ)*decay (k u) (n u)^(m u)) atTop (𝓝 lam))
    (depth : Tendsto (fun u => decay (k u) (n u)^(t u)) atTop (𝓝 β))
    (far : Tendsto (fun u => decay (k u) (n u)^(m u-t u-1)) atTop (𝓝 0))
    (pen : ∀ j : ℕ, Tendsto (fun u => penalty (k u+n u-1) (k u-1) (j*(m u+t u))) atTop (𝓝 0))
    (j : ℕ) :
    Tendsto (fun u => moment (finRotate (k u)) (n u) (m u) (t u) j)
      atTop (𝓝 ((lam*(2-β))^j/j.factorial)) := by
  let r := fun u => decay (k u) (n u)
  let x := fun u => intensity (k u) (n u) (m u) (t u)
  let K := fun u => (k u:ℝ)
  let V := fun u => K u*r u^(m u-1)
  let L := fun u => (3:ℝ)^j*(V u)^j*penalty (k u+n u-1) (k u-1) (j*(m u+t u))
  let A := fun u => ((j:ℝ)*(4*2^(j-1)))*(V u)^j*r u^(m u-t u-1)
  let B := fun u => (2/K u)*(K u*x u)^j
  obtain ⟨edge,scale⟩ := key_limit k n m t (inside.mono fun u h => by omega) base full depth
  have main := coefficient k x j grow scale
  have top : Tendsto K atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have lLim : Tendsto L atTop (𝓝 0) := by
    simpa only [mul_zero] using (((edge.pow j).const_mul ((3:ℝ)^j)).mul (pen j))
  have aLim : Tendsto A atTop (𝓝 0) := by
    simpa only [mul_zero] using (((edge.pow j).const_mul ((j:ℝ)*(4*2^(j-1)))).mul far)
  have bLim : Tendsto B atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop top).mul (scale.pow j)
  let obs := fun u => moment (finRotate (k u)) (n u) (m u) (t u) j
  let model := fun u => ((k u).choose j:ℝ)*(x u)^j
  have bound : ∀ᶠ u in atTop, |obs u-model u| ≤ L u+A u+B u := by
    filter_upwards [grow.eventually_ge_atTop 3,inside,room j] with u ku h fit
    have kp : 0<k u := by omega
    let : Nonempty (Fin (k u)) := ⟨⟨0,kp⟩⟩
    obtain ⟨one,two⟩ := rotations ku
    have fj : j*(m u+t u)<n u := (Nat.mul_le_mul_right _ (show j ≤ j+2 by omega)).trans_lt fit
    have h0 := finite_bound (finRotate (k u)) one two (n:=n u) h fj
    simp only [Fintype.card_fin] at h0
    have h1 := count_errors (k u) (n u) (m u) (t u) j
    have h2 := count_touch (j:=j) kp h fit
    have h3 := count_neighbors (j:=j) kp (x u) (intensity_nonneg ..)
    apply h0.trans
    dsimp [L,A,B,V,K,r]
    rw [mul_add]
    exact add_le_add (add_le_add h1 h2) h3
  have upper : Tendsto (fun u => L u+A u+B u) atTop (𝓝 0) := by
    simpa only [add_zero] using (lLim.add aLim).add bLim
  have small := squeeze_zero' (Eventually.of_forall (fun u => abs_nonneg (obs u-model u))) bound upper
  have delta : Tendsto (fun u => obs u-model u) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr small
  simpa only [model,obs,zero_add,sub_add_cancel] using delta.add main

#print axioms moments

end Green39SpacingTailSparsity
