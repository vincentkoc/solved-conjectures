import CunninghamPrivateFactorDeficit
import CunninghamPrivateFactorScales

/-! Relative density among ordinary prime seeds, with sub-log-log depth
and a unique set of large prime divisors for each positive orbit site. -/
namespace CunninghamChain.PrivateFactors
open Finset Filter Real Topology Asymptotics PrimeSeedSieve
open scoped Classical
noncomputable section

private theorem deficient_mono (x H : ℕ) {a b : ℝ} (le : a≤b) :
    deficient x H a ⊆ deficient x H b := by
  intro p hp
  unfold deficient at *
  simp only [mem_filter] at *
  obtain ⟨mem,c,j,hj,h⟩ := hp
  exact ⟨mem,c,j,hj,h.trans_le le⟩

private theorem ratio_bound {n H P μ B δ : ℝ} (pp : 0<P) (hn : 0≤H)
    (m : 1≤μ) (dp : 0<δ) (err : B≤P)
    (count : n*(δ*μ)^2≤2*H*(P*μ+(3+2*μ)*B)) :
    n/P ≤ (12/δ^2)*(H/μ) := by
  have mp : 0<μ := by linarith
  have e : P*μ+(3+2*μ)*B ≤ 6*P*μ := by
    have h := mul_le_mul_of_nonneg_left err (by positivity : 0≤3+2*μ)
    nlinarith [mul_nonneg pp.le (sub_nonneg.mpr m)]
  have h := count.trans (mul_le_mul_of_nonneg_left e (by positivity))
  apply (div_le_iff₀ pp).mpr
  field_simp [dp.ne',mp.ne']
  have raw : (n*δ^2*μ)*μ ≤ (12*H*P)*μ := by nlinarith only [h]
  have reduced := (mul_le_mul_iff_left₀ mp).mp raw
  nlinarith only [reduced]

theorem private_factor_density_of_bv (bv : PrimeSeedSieve.BombieriVinogradov)
    (H : ℕ→ℕ) (slow : (fun x => (H x:ℝ)) =o[atTop] loglogN) (ε : ℝ) (ep : 0<ε) :
    Tendsto (fun x => ((deficient x (H x) ((1-ε)*loglogN x)).card:ℝ)/x.primeCounting) atTop (𝓝 0) := by
  let δ := min (ε/2) (1/2)
  have dp : 0<δ := lt_min (by linarith) (by norm_num)
  have de : 2*δ≤ε := by have h := min_le_left (ε/2) (1/2:ℝ); dsimp [δ];linarith
  have dh : δ≤1/2 := min_le_right ..
  have hsmall := slow.bound (show 0<δ/4 by positivity)
  have lim : Tendsto (fun x => (24/δ^2)*((H x:ℝ)/loglogN x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=24/δ^2)).mul slow.tendsto_div_nhds_zero
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  filter_upwards [moving_mass,discrepancy_small bv,hsmall,loglog_top.eventually_ge_atTop 2,
    loglog_top.eventually_ge_atTop (2*(1-log (1/8:ℝ))/δ),eventually_ge_atTop 2] with x hm he hs hl hb hx
  let L := loglogN x
  let μ := mass (moduli (H x) (sampleCut x))
  have lp : 0<L := by dsimp [L]; linarith
  have Hbound : (H x:ℝ)≤δ/4*L := by simpa [Real.norm_eq_abs,abs_of_nonneg lp.le,L] using hs
  have constant := (div_le_iff₀ dp).mp hb
  have mu : (1-δ)*L≤μ := by
    have h := hm (H x)
    change L+log (1/8:ℝ)-(2*(H x:ℝ)+1)≤μ at h
    change _ ≤ L*δ at constant
    linarith
  have half : L/2≤μ := by nlinarith [mul_nonneg (sub_nonneg.mpr dh) lp.le]
  have one : 1≤μ := by change 2≤L at hl;linarith
  have mp : 0<μ := by linarith
  have cutoff_le : (1-ε)*L≤μ-δ*μ := by
    have h := mul_le_mul_of_nonneg_left mu (by linarith : 0≤1-δ)
    nlinarith [mul_nonneg (sq_nonneg δ) lp.le,mul_nonneg (sub_nonneg.mpr de) lp.le]
  have count := finite_deficit x (H x) (sampleCut x) (δ*μ) (mul_pos dp mp)
  have pp : 0<(x.primeCounting:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero fun h => by have := Nat.primeCounting_eq_zero_iff.mp h;omega)
  have bound := ratio_bound pp (Nat.cast_nonneg (H x)) one dp he count
  have incl := (Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card (deficient_mono x (H x) cutoff_le))
  calc
    _ ≤ _ := (div_le_div_of_nonneg_right incl pp.le).trans bound
    _ ≤ (12/δ^2)*((H x:ℝ)/(L/2)) := by gcongr
    _ = _ := by dsimp [L];ring

#print axioms private_factor_density_of_bv
end
end CunninghamChain.PrivateFactors
