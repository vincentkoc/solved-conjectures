import ThetaHorizontalShellDecay

/-! A prime with small canonical theta sum must enter a sparse horizontal shell. -/
namespace Arxiv.«2501.03234».ThetaHorizontalPrimeObstruction
open Filter Real Finset ThetaHorizontalCommonPeriod ThetaHorizontalShellSignal ThetaHorizontalShellDecay
open ThetaHorizontalWitness ThetaReciprocalResonance
noncomputable section

theorem prime_obstruction {ε : ℝ} (hε : 0<ε) (k₀ : ℕ) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → (S p:ℝ)≤(p:ℝ)*log p/100 →
      ∃ k≥k₀,∃ N∈Icc (2^k) (2*2^k),window p N (1/8) ∧ horizontalSignal p N ∧
        2*2^k<p ∧ fraction k≤((2:ℝ)^k)^(-1+ε) ∧
        ∃ u∈classes k,(u:ZMod (period (2*2^k)))=(p:ZMod (period (2*2^k))) := by
  have hbundle : ∀ᶠ k : ℕ in atTop, k₀≤k ∧ 4≤k ∧ 8*budget k≤2^k ∧ fraction k≤((2:ℝ)^k)^(-1+ε) := by
    filter_upwards [eventually_ge_atTop k₀,eventually_ge_atTop 4,fit,decay hε] with k a b c d
    exact ⟨a,b,c,d⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp hbundle
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he := tendsto_exp_atTop.comp (((tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp hn)).atTop_div_const
    (by norm_num : (0:ℝ)<512)))
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp hn
  filter_upwards [ThetaHorizontalWitness.witness (by norm_num : (0:ℝ)<1/8),he.eventually_ge_atTop ((2:ℝ)^K),
    ht.eventually_gt_atTop 2] with p h hx h₂
  intro hp ho hsmall
  obtain ⟨N,hw,hs⟩ := h hp ho hsmall
  change (2:ℝ)^K≤exp (sqrt (log (p:ℝ))/512) at hx
  have hkN : 2^K≤N := by exact_mod_cast hx.trans hw.1
  have hN : N≠0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hkN).ne'
  let k := Nat.log 2 N
  obtain ⟨hk₀,hk,hfit,hfrac⟩ := hK k ((Nat.le_log_iff_pow_le (by decide) hN).mpr hkN)
  have hlow : 2^k≤N := Nat.pow_log_le_self 2 hN
  have hhigh : N≤2*2^k := by
    have hh := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
    simpa only [k,pow_succ,Nat.mul_comm] using hh
  have hpos : 0<(p:ℝ) := by exact_mod_cast hp.pos
  change 2<(p:ℝ)^(1/8:ℝ) at h₂
  have hR : 2*(N:ℝ)<p := by
    calc
      _ ≤ 2*((p:ℝ)^(3/4+1/8:ℝ)) := mul_le_mul_of_nonneg_left hw.2.1 (by norm_num)
      _ < (p:ℝ)^(1/8:ℝ)*(p:ℝ)^(3/4+1/8:ℝ) := mul_lt_mul_of_pos_right h₂ (rpow_pos_of_pos hpos _)
      _ = _ := by rw [←rpow_add hpos];norm_num
  have hrp : 2*2^k<p := by
    apply (Nat.mul_le_mul_left 2 hlow).trans_lt
    exact_mod_cast hR
  have h4 : 4≤2*2^k := by
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
    omega
  obtain ⟨u,hu,hu'⟩ := lift h4 hp hrp hhigh hs
  exact ⟨k,hk₀,N,mem_Icc.mpr ⟨hlow,hhigh⟩,hw,hs,hrp,hfrac,u,
    contains hk hfit (mem_Icc.mpr ⟨hlow,hhigh⟩) u hu',hu⟩

#print axioms prime_obstruction
end
end Arxiv.«2501.03234».ThetaHorizontalPrimeObstruction
