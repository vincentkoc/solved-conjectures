import Erdos478JointSpacingDensity

/-! Density-one separation allows erasure diameter p/(log p)^c for every fixed gap cutoff. -/
namespace Erdos478.HalfDeficitDensity
open PrimeSpacing Real Filter Topology Finset
noncomputable section

theorem log_cuts_absorb (B K : ℕ) {a c : ℝ} (lt : a < c) :
    ∀ᶠ p : ℕ in atTop, B*(logCut c p + K+1) ≤ logCut a p := by
  have logUp : Tendsto (fun p : ℕ => log p) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have first : Tendsto (fun p : ℕ => (B:ℝ)/(log p)^(c-a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (sub_pos.mpr lt)).comp logUp)
  have second : Tendsto (fun p : ℕ => (log p)^a/(p:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := first.add (second.const_mul ((B:ℝ)*(K+1)))
  have limit : ∀ᶠ p : ℕ in atTop,
      (B:ℝ)/(log p)^(c-a)+(B*(K+1))*((log p)^a/p) ≤ 1 := by
    apply (small.eventually_le_const (by simp : (0:ℝ)+B*(K+1)*0 < 1)).mono
    intro _ h
    exact h
  filter_upwards [limit,eventually_gt_atTop 1] with p h hp
  have pp : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have ll := log_pos (show (1:ℝ)<p by exact_mod_cast hp)
  have pa := rpow_pos_of_pos ll a
  have pc := rpow_pos_of_pos ll c
  have pd := rpow_pos_of_pos ll (c-a)
  have powers : (log p)^c=(log p)^(c-a)*(log p)^a := by
    rw [← rpow_add ll,sub_add_cancel]
  apply Nat.le_floor
  push_cast
  apply (le_div_iff₀ pa).mpr
  have flo : (logCut c p:ℝ) ≤ (p:ℝ)/(log p)^c := Nat.floor_le (by positivity)
  calc
    _ ≤ ((B:ℝ)*((p:ℝ)/(log p)^c + K + 1))*(log p)^a := by gcongr
    _ = ((B:ℝ)/(log p)^(c-a)+(B*(K+1))*((log p)^a/p))*p := by
      rw [powers]
      field_simp [pa.ne',pp.ne',pd.ne']
      ring
    _ ≤ p := by simpa using mul_le_mul_of_nonneg_right h pp.le

theorem fixed_gaps_separate (K : ℕ) {a c : ℝ} (lt : a < c) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Separated a p → ¬ Cluster p K (logCut c p+K) := by
  filter_upwards [log_cuts_absorb ((K*K)^2) K lt] with p budget prime sep
  rintro ⟨i,j,k,l,hit,other,one,two,ord,dist,ne⟩
  apply (separated_iff prime a).mp sep
  refine ⟨i,j,k,l,hit,other,ord,ne,?_⟩
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul one two) 2)
    (Nat.succ_le_succ dist)).trans budget

#print axioms log_cuts_absorb
#print axioms fixed_gaps_separate
end
end Erdos478.HalfDeficitDensity
