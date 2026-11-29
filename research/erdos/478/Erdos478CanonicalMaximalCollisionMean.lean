import Erdos478CriticalCollisionWindows

/-! A positive fraction at a fixed critical span, and a density-one set for arbitrarily slow thinning. -/
namespace Erdos478.MaximalWindows
open Real Filter Topology Finset PrimeSpacing
noncomputable section

theorem fixed_collision_fraction {α e η : ℝ} (nn : 0≤α) (pos : 0<e) (lt : e<1) (extra : 0<η) :
    ∀ᶠ X : ℕ in atTop,1-(2*criticalFee*α+η)/e≤primeFraction X
      (fun p => CollisionAccurate p (criticalCap α p) e ∧ Accurate p (criticalCap α p) e) := by
  let B := criticalCap α
  let f (p : ℕ) := min 1 (maximalEnergy p (B p))
  let P (p : ℕ) := CollisionAccurate p (B p) e ∧ Accurate p (B p) e
  have posf (p : ℕ) : 0≤f p := le_min zero_le_one (energy_nonneg ..)
  apply critical_event_fraction nn pos extra f (fun p => ⟨posf p,min_le_left ..⟩) (fun _ => min_le_right ..) P
  intro p _ bad
  apply le_min lt.le
  by_contra! small
  exact bad ⟨(collision_accurate_iff pos.le).mpr small.le,
    (accurate_iff pos.le).mpr ((loss_le_collision_max p (B p)).trans small.le)⟩

theorem three_quarters_collision_windows :
    ∀ᶠ X : ℕ in atTop,3/4≤primeFraction X (fun p =>
      CollisionAccurate p (criticalCap (1/200000) p) (1/4) ∧ Accurate p (criticalCap (1/200000) p) (1/4)) := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have den : (1/2:ℝ)≤log 2 := by norm_num at h ⊢;linarith only [h]
  have fee : criticalFee≤4624 := by
    unfold criticalFee
    have s : 2304/log 2≤4608 := (div_le_iff₀ (log_pos (by norm_num))).mpr (by linarith only [den])
    linarith only [s]
  filter_upwards [fixed_collision_fraction (by norm_num : (0:ℝ)≤1/200000)
    (by norm_num : (0:ℝ)<1/4) (by norm_num : (1/4:ℝ)<1) (by norm_num : (0:ℝ)<1/100)] with X bound
  exact le_trans (by linarith only [fee]) bound

theorem slow_thinning (L : ℕ→ℝ) (grow : Tendsto L atTop atTop) :
    Tendsto (fun p : ℕ => ((⌊scale p/L p⌋₊:ℕ):ℝ)/scale p) atTop (𝓝 0) := by
  have decay : Tendsto (fun p : ℕ => 1/L p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop grow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
  · filter_upwards [scale_grows.eventually_gt_atTop 0] with p pos
    exact div_nonneg (Nat.cast_nonneg _) pos.le
  · filter_upwards [scale_grows.eventually_gt_atTop 0,grow.eventually_gt_atTop 0] with p sp lp
    apply (div_le_iff₀ sp).mpr
    exact (Nat.floor_le (div_nonneg sp.le lp.le)).trans_eq (by ring)

theorem thinning_energy_mean (L : ℕ→ℝ) (grow : Tendsto L atTop atTop) :
    Tendsto (fun X => primeMean X (fun p => maximalEnergy p ⌊scale p/L p⌋₊)) atTop (𝓝 0) :=
  critical_energy_mean (slow_thinning L grow)

/-- Both conclusions require decay only along the prime filter of the host problem. -/
theorem prime_profile_windows {b : ℕ→ℕ}
    (short : Tendsto (fun p : ℕ => (b p:ℝ)/scale p)
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 0)) :
    Tendsto (fun X => primeMean X (fun p => maximalEnergy p (b p))) atTop (𝓝 0) ∧
    ∃ τ : ℕ→ℝ,Antitone τ ∧ (∀ p,0<τ p) ∧ Tendsto τ atTop (𝓝 0) ∧
      Tendsto (fun X => primeFraction X (fun p =>
        CollisionAccurate p (b p) (τ p) ∧ Accurate p (b p) (τ p) ∧ ∀ H≤b p,
          EndpointSpacing.worstRelativeLoss p H≤(1+H*τ p)/(H+1))) atTop (𝓝 1) := by
  let c (n : ℕ) := if n.Prime then b n else 0
  have hc : Tendsto (fun n : ℕ => (c n:ℝ)/scale n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε ep
    have h := eventually_inf_principal.mp ((Metric.tendsto_nhds.mp short) ε ep)
    filter_upwards [h] with n hn
    by_cases prime : n.Prime
    · simpa [c,prime] using hn prime
    · simpa [c,prime] using ep
  constructor
  · apply (critical_energy_mean hc).congr
    intro X
    unfold primeMean
    congr 1
    apply sum_congr rfl
    intro p hp
    simp [c,(Nat.mem_primesLE.mp hp).2]
  · obtain ⟨τ,anti,pos,lim,dense⟩ := critical_collision_windows hc
    refine ⟨τ,anti,pos,lim,eventual_prime_fraction dense ?_⟩
    exact Eventually.of_forall fun p prime h => by simpa [c,prime] using h

#print axioms prime_profile_windows
#print axioms fixed_collision_fraction
#print axioms three_quarters_collision_windows
#print axioms slow_thinning
#print axioms thinning_energy_mean
end
end Erdos478.MaximalWindows