import ThetaCalibratedLowerTriangle

/-! Size and error budgets for aspect ratios up to exp(a sqrt(log p)). -/
namespace Arxiv.«2501.03234».ThetaTriangleAspectScale
open Filter Real ThetaUpperTriangleScales ThetaUpperTriangleMainTerm
open scoped Topology
noncomputable section

def root (p : ℕ) := √(log (p:ℝ))
theorem root_top : Tendsto root atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem loss_ratio : Tendsto (fun p : ℕ => loss p/root p) atTop (𝓝 0) := by
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog : Tendsto (fun p : ℕ => log (log p)/root p) atTop (𝓝 0) := by
    have hw := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp hL
    apply hw.congr';filter_upwards with p
    change log (log (p:ℝ))/(log (p:ℝ))^((1:ℝ)/2)=log (log (p:ℝ))/√(log (p:ℝ))
    rw [sqrt_eq_rpow]
  have h₀ : Tendsto (fun p : ℕ => (1+log 2)/root p) atTop (𝓝 0) := root_top.const_div_atTop _
  have ht := h₀.add hlog
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [loss_top.eventually_ge_atTop 0] with p hp
    exact div_nonneg hp (sqrt_nonneg _)
  · filter_upwards [hL.eventually_ge_atTop 1] with p hp
    change 1≤log (p:ℝ) at hp
    have hlog' := log_le_log (show 0<L p by dsimp [L];linarith) (show L p≤2*log p by dsimp [L];linarith)
    rw [log_mul (by norm_num) (by linarith : log (p:ℝ)≠0)] at hlog'
    change loss p/root p≤(1+log 2)/root p+log (log p)/root p
    rw [←add_div];apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    dsimp [loss];linarith only [hlog']

theorem fit (a : ℝ) : ∀ᶠ p : ℕ in atTop,∀ Y : ℕ,0<Y → log (Y:ℝ)≤a*root p → Y*radius p≤p/2 := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [root_top.eventually_ge_atTop (2*a),hl.eventually_ge_atTop 16,
    ThetaCalibratedLowerTriangle.loss_small (by norm_num : (0:ℝ)<1/16), eventually_ge_atTop (1:ℕ)] with p hr hL hsm hp
  change 16≤log (p:ℝ) at hL
  intro Y hY h
  have hY' : 0<(Y:ℝ) := Nat.cast_pos.mpr hY
  have hp' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hroot : (root p)^2=log (p:ℝ) := sq_sqrt (by linarith)
  have h₀ : 0≤root p := sqrt_nonneg _
  have haf : a*root p≤log (p:ℝ)/2 := by nlinarith only [hroot,mul_le_mul_of_nonneg_right hr h₀]
  have h₁ : 1≤L p := by dsimp [L];linarith
  have hx : 0<L p := by linarith
  have hR : (radius p:ℝ)≤2*(L p)^2 := by
    have hceil : (radius p:ℝ)<(L p)^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    nlinarith only [hceil,one_le_pow₀ h₁ (n:=2)]
  have hU : 4*Y*(L p)^2≤(p:ℝ) := by
    apply (log_le_log_iff (by positivity) hp').mp
    rw [log_mul (by positivity) (pow_pos hx _).ne',log_mul (by norm_num) hY'.ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    dsimp only [loss] at hsm
    linarith only [h,haf,hsm,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),hL]
  have hab : 2*(Y:ℝ)*radius p≤p := by
    nlinarith only [hU,mul_le_mul_of_nonneg_left hR hY'.le]
  have hz : 2*Y*radius p≤p := by exact_mod_cast hab
  rw [Nat.mul_assoc] at hz
  omega

theorem coefficient (a : ℝ) :
    Tendsto (fun p : ℕ => (2/root p+a)*(513*(loss p/root p)+128*a)) atTop (𝓝 (128*a^2)) := by
  have hf := (root_top.const_div_atTop (2:ℝ)).add_const a
  have hg := (loss_ratio.const_mul 513).add_const (128*a)
  have h := hf.mul hg
  rw [show (0+a)*(513*0+128*a)=128*a^2 by ring] at h
  exact h

#print axioms loss_ratio
#print axioms fit
#print axioms coefficient
end
end Arxiv.«2501.03234».ThetaTriangleAspectScale
