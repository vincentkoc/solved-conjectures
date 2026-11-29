import ThetaPrefixAntidiagonal

/-! Sharp first-order mass and partial sum of the full signed transfer iterates. -/
noncomputable section
open Set Finset Filter Topology Asymptotics
namespace Arxiv.«2501.03234».ThetaSharpPrefixMass
open ThetaPrefixNeutralBranch ThetaPrefixShrinkingIntervals ThetaPrefixAntidiagonal

def mass (n : ℕ) : ℝ := tailIntegral 0 (density n)

theorem one_step : Tendsto (fun n : ℕ => ((n : ℝ)+1)*mass n) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := tendsto_const_nhds.sub negligible (a := (1 : ℝ))
  rw [sub_zero] at h
  apply h.congr
  intro n
  have he := transport (n+1) 0
  simp only [Nat.zero_add,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at he
  have hr : (∑ k ∈ range (n+1), scaled k (n-k)) =
      ((n : ℝ)+1+1)*(∑ k ∈ range (n+1), tailIntegral (n-k) (errorTerm k)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by simpa using hk
    unfold scaled
    rw [Nat.cast_sub hk']
    ring
  simp only [hr,mass,Nat.cast_add,Nat.cast_one]
  have hn : (n : ℝ)+1+1 ≠ 0 := by positivity
  have hm := congrArg (fun a : ℝ => ((n : ℝ)+1+1)*a) he
  change ((n : ℝ)+1+1)*(_+_) = ((n : ℝ)+1+1)*_ at hm
  rw [mul_add,mul_inv_cancel₀ hn] at hm
  linarith

private def reciprocal (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

lemma sum_reciprocal (n : ℕ) : (∑ i ∈ range n, reciprocal i) = (harmonic n : ℝ) := by
  simp [reciprocal,harmonic]

theorem logarithmic :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, mass i) / Real.log n) atTop (𝓝 1) := by
  let H (n : ℕ) := (harmonic n : ℝ)
  let L (n : ℕ) := Real.log n
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun n => H n - L n) atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hH : Tendsto H atTop atTop := by
    simpa using hdiff.add_atTop hL
  have hrat : (fun n => mass n) ~[atTop] reciprocal := by
    apply isEquivalent_of_tendsto_one
    change Tendsto (fun n => mass n / reciprocal n) atTop (𝓝 1)
    simpa [reciprocal,div_eq_mul_inv,mul_comm] using one_step
  have sumH : Tendsto (fun n => ∑ i ∈ range n, reciprocal i) atTop atTop := by
    simpa only [sum_reciprocal] using hH
  have hsum := hrat.isLittleO.sum_range (fun n => by dsimp [reciprocal]; positivity) sumH
  have hM : (fun n => ∑ i ∈ range n, mass i) ~[atTop] H := by
    change (fun n => (∑ i ∈ range n, mass i) - (harmonic n : ℝ)) =o[atTop] H
    simpa only [Pi.sub_apply,sum_sub_distrib,sum_reciprocal,H] using hsum
  have hHL : H ~[atTop] L := by
    apply isEquivalent_of_tendsto_one
    have he := (hdiff.div_atTop hL).add_const 1
    rw [zero_add] at he
    apply he.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    change (H n-L n)/L n+1 = H n/L n
    field_simp [ne_of_gt hn]
    ring
  exact (isEquivalent_iff_tendsto_one (hL.eventually_ne_atTop 0)).mp (hM.trans hHL)

#print axioms one_step
#print axioms logarithmic

end Arxiv.«2501.03234».ThetaSharpPrefixMass
