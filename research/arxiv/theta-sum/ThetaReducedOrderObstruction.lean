import ThetaReducedOrderFactors

/-! A logarithmic common-factor cutoff leaves negative mass on reduced rational pairs. -/
namespace Arxiv.«2501.03234».ThetaReducedOrderObstruction
open Finset Filter Real ThetaBourgainGaraev ThetaBoundedOrderPrimes ThetaTwoOrderScales
open ThetaRemainingNegativeRows (outside)
open ThetaSeparatedTriangleObstruction (width)
open ThetaReducedPairCost (clipped)
noncomputable section

def denominator (p : ℕ) := rowHeight p
def numerator (p : ℕ) := ⌊exp ((log (p:ℝ))^(1/4:ℝ))⌋₊
def common (p : ℕ) := ⌈1024*(1+log (p:ℝ))⌉₊
def residual (p : ℕ) := clipped p (width (1/32) p) (common p)
    (outside p (bad p (denominator p))) (outside p (bad p (numerator p)))

theorem heights : ∀ᶠ p : ℕ in atTop, common p≤numerator p ∧ numerator p≤denominator p := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp ht).eventually_ge_atTop 10000000]
    with p hL ht
  let u := log (p:ℝ)
  let t := u^(1/4:ℝ)
  change 1≤u at hL
  change 10000000≤t at ht
  have hu : 0≤u := by linarith
  have ht₀ : 0≤t := by linarith
  have h₄ : t^4=u := by dsimp [t];rw [←rpow_natCast,←rpow_mul hu];norm_num
  have h₂ : t^2=√u := by dsimp [t];rw [←rpow_natCast,←rpow_mul hu,sqrt_eq_rpow];norm_num
  have hceil : (common p:ℝ)<1024*(1+u)+1 := Nat.ceil_lt_add_one (by positivity)
  have hpow := pow_div_factorial_le_exp t ht₀ 5
  norm_num at hpow
  have hb : (common p:ℝ)≤exp t := by
    nlinarith only [hceil,hpow,mul_le_mul_of_nonneg_right ht (pow_nonneg ht₀ 4),h₄,hL]
  refine ⟨Nat.le_floor hb,Nat.floor_le_floor (exp_le_exp.mpr ?_)⟩
  change t≤√u/8192
  nlinarith only [mul_le_mul_of_nonneg_right ht ht₀,h₂]

theorem factors : ∀ᶠ p : ℕ in atTop,p.Prime → ∀ j∈outside p (bad p (denominator p)),
    ∀ k∈outside p (bad p (numerator p)),Nat.gcd (2*j+1) (2*k+1)≤common p →
    let g := Nat.gcd (2*j+1) (2*k+1)
    ∃ q∈((2*j+1)/g).primeFactors,∃ r∈((2*k+1)/g).primeFactors,q≠r ∧
      ∃ hc : p.Coprime q,∃ hd : p.Coprime r,
        denominator p<orderOf (ZMod.unitOfCoprime p hc) ∧ numerator p<orderOf (ZMod.unitOfCoprime p hd) := by
  filter_upwards [heights] with p h
  intro hp j hj k hk hg
  exact ThetaReducedOrderFactors.pair hp hj hk ((hg.trans h.1).trans h.2) (hg.trans h.1)

theorem original (estimate : InitialSumEstimate) : ∀ᶠ p : ℕ in atTop,
    p.Prime → _root_.Odd p → (S p:ℝ)≤1/100*p*log (p:ℝ) → residual p< -(1/4)*p*log (p:ℝ) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ThetaTwoOrderObstruction.fourth_root estimate,ht.eventually_ge_atTop 1]
    with p h hL
  intro hp ho hs
  let L := log (p:ℝ)
  change 1≤L at hL
  have hY : 0<width (1/32) p := (Nat.one_le_floor_iff _).mpr (one_le_exp
    (mul_nonneg (by norm_num) (sqrt_nonneg _)))
  have hg : 1024*(1+L)≤(common p:ℝ) := Nat.le_ceil _
  have hg' : 0<common p := by exact_mod_cast (show 0<(common p:ℝ) by linarith)
  have hcost := ThetaReducedPairCost.finite hY hg'
    (R:=outside p (bad p (denominator p))) (filter_subset ..) (outside p (bad p (numerator p)))
  have hH : (harmonic p:ℝ)≤1+L := harmonic_le_one_add_log _
  have hH₀ : 0≤(harmonic p:ℝ) := by unfold harmonic;positivity
  have hH₂ : (harmonic p:ℝ)^2≤L/256*common p/2 := by
    have hh := pow_le_pow_left₀ hH₀ hH 2
    have hm := mul_le_mul_of_nonneg_left hg (show 0≤L by linarith)
    have hsq := mul_nonneg (show 0≤L-1 by linarith) (show 0≤L+1 by linarith)
    nlinarith only [hh,hm,hsq]
  have hB : 2*(p:ℝ)*(harmonic p:ℝ)^2/common p≤p*L/256 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hg')).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hH₂ (Nat.cast_nonneg p (α:=ℝ))]
  have hneg := h hp ho hs
  change ThetaCoordinateRestriction.mass p (width (1/32) p) (outside p (bad p (denominator p)))
    (outside p (bad p (numerator p))) < -(13/48)*(p:ℝ)*L at hneg
  have hl := (abs_le.mp (hcost.trans hB)).1
  unfold residual
  change _< -(1/4)*(p:ℝ)*L
  nlinarith only [hl,hneg,mul_nonneg (Nat.cast_nonneg p (α:=ℝ)) (show 0≤L by linarith)]

theorem growth (estimate : InitialSumEstimate)
    (h : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → -(1/4)*p*log (p:ℝ)≤residual p)
    (n : ℕ) : type_of% (conjecture_4_4 n) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [original estimate,h,ht.eventually_gt_atTop (100*(n:ℝ))] with p h₀ h₁ hl
  intro hp ho
  have hS : 1/100*p*log (p:ℝ)<(S p:ℝ) := lt_of_not_ge (fun he => (h₀ hp ho he).not_ge (h₁ hp ho))
  change 100*(n:ℝ)<log (p:ℝ) at hl
  have h₂ := mul_lt_mul_of_pos_right hl (Nat.cast_pos.mpr hp.pos)
  exact_mod_cast (show (n:ℝ)*p<(S p:ℝ) by linarith only [hS,h₂])

#print axioms factors
#print axioms heights
#print axioms original
#print axioms growth
end
end Arxiv.«2501.03234».ThetaReducedOrderObstruction
