import ThetaExtremeHardyComplement
import ThetaAbsoluteHardyRows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Removing the small rows costs o(1) in every normalized moment of degree greater than one. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMomentCutoff
open ThetaHardyExtremeCutoff ThetaSignedRowRemainder
open ThetaRowVariationLower (root root_cap)
open ThetaRowLabelPacking (cap)

def value (p h : ℕ) := (S' h p : ℝ)/(p : ℝ)
def small (p H : ℕ) := evenRows p \ extreme p H
def tail (p H : ℕ) (d : ℝ) := ∑ h ∈ small p H, |value p h|^(1+d)
def bound (p : ℕ) (d : ℝ) := (2/(p : ℝ)^(1/8 : ℝ))^d * (1+4*(harmonic (p/2) : ℝ)^2)

theorem growing : ∀ᶠ p : ℕ in atTop, eligible p (root p) := by
  have ht : Tendsto root atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/8)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop 324] with p hp
  let K := root p
  change 324 ≤ K at hp
  have hroot := root_cap (p:=p) hp
  have hm : 4*cap (2*K+1) ≤ p.sqrt := Nat.le_sqrt.mpr (by nlinarith only [hroot])
  have hlarge : 6*((K+1)*(2*K+1)) < 4*cap (2*K+1) := by
    unfold cap
    nlinarith only [hp,sq_nonneg (K:ℤ)]
  have hfactor : 6*((K+1)*(2*K+1)) < p.sqrt := hlarge.trans_le hm
  have h₀ : 0<p.sqrt := by omega
  have hc : cost p ≤ 6*p.sqrt := by unfold cost;omega
  change eligible p K
  have hk : K ≤ (K+1)*(2*K+1) := by nlinarith only [Nat.zero_le (K^2)]
  refine ⟨by omega,by omega,?_⟩
  calc
    _ ≤ (6*p.sqrt)*((K+1)*(2*K+1)) := Nat.mul_le_mul_right _ hc
    _ = p.sqrt*(6*((K+1)*(2*K+1))) := by ring
    _ < p.sqrt*p.sqrt := Nat.mul_lt_mul_of_pos_left hfactor h₀
    _ ≤ p := Nat.sqrt_le p

theorem small_rows {p : ℕ} [Fact p.Prime] (hp : p%2=1) {d : ℝ} (hd : 0<d) :
    tail p (root p) d ≤ bound p d := by
  let x : ℝ := (p : ℝ)^(1/8 : ℝ)
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hx : 0<x := rpow_pos_of_pos hpos _
  have hfloor : x < (root p : ℝ)+1 := Nat.lt_floor_add_one x
  have hr : 0 < 2*(root p : ℝ)+1 := by positivity
  let A := small p (root p)
  have hs : A ⊆ evenRows p := sdiff_subset
  have hbound (h : ℕ) (hh : h ∈ A) : |value p h| ≤ 2/x := by
    have hf := mem_sdiff.mp hh
    have he : |(S' h p : ℝ)| ≤ cutoff p (root p) := by
      by_contra! ha
      exact hf.2 (mem_filter.mpr ⟨hf.1,ha⟩)
    unfold value
    rw [abs_div,abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    apply he.trans
    unfold cutoff
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hr hx).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hfloor,Nat.cast_nonneg (α:=ℝ) (root p)])
      (by positivity)
  have hsum : ∑ h ∈ A, |value p h| ≤ 1+4*(harmonic (p/2) : ℝ)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
    simp only [value,abs_div,abs_of_pos hpos,← sum_div]
    exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using ThetaAbsoluteHardyRows.terminal hp)
  calc
    tail p (root p) d ≤ ∑ h ∈ A, (2/x)^d*|value p h| := by
      apply sum_le_sum
      intro h hh
      rw [add_comm,rpow_add_one' (abs_nonneg _) (by linarith : d+1≠0)]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) (hbound h hh) hd.le) (abs_nonneg _)
    _ = (2/x)^d * ∑ h ∈ A, |value p h| := by rw [mul_sum]
    _ ≤ bound p d := mul_le_mul_of_nonneg_left hsum (rpow_nonneg (by positivity) _)

theorem vanishing {d : ℝ} (hd : 0<d) : Tendsto (fun p : ℕ => bound p d) atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := (isLittleO_log_rpow_rpow_atTop 2 (by positivity : 0< d/8)).tendsto_div_nhds_zero.comp hn
  have hlim : Tendsto (fun p : ℕ => (17*(2:ℝ)^d)*(log p)^2/(p : ℝ)^(d/8)) atTop (𝓝 0) := by
    have h := hl.const_mul (17*(2:ℝ)^d)
    simpa only [Function.comp_def,Pi.div_apply,rpow_two,mul_zero,mul_div_assoc] using h
  apply squeeze_zero' _ _ hlim
  · filter_upwards with p
    unfold bound
    positivity
  · filter_upwards [(tendsto_log_atTop.comp hn).eventually_ge_atTop 1,eventually_ge_atTop 2] with p hlog hp
    change 1 ≤ log p at hlog
    have hp' : (0:ℝ)<p := Nat.cast_pos.mpr (by omega)
    have hn₀ : 0<p/2 := by omega
    have hlog' := log_le_log (Nat.cast_pos.mpr hn₀ : (0:ℝ)<↑(p/2 : ℕ)) (by
      exact_mod_cast Nat.div_le_self p 2 : (↑(p/2 : ℕ) : ℝ) ≤ p)
    have hm := (harmonic_le_one_add_log (p/2)).trans (by linarith only [hlog',hlog] : 1+log (↑(p/2 : ℕ) : ℝ) ≤ 2*log p)
    have hhm : 0 ≤ (harmonic (p/2) : ℝ) := by exact_mod_cast (harmonic_pos hn₀.ne').le
    have hg := pow_le_pow_left₀ hhm hm 2
    have hmass : 1+4*(harmonic (p/2) : ℝ)^2 ≤ 17*(log p)^2 := by
      nlinarith only [hg,mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hlog]
    unfold bound
    rw [div_rpow (by norm_num) (rpow_nonneg hp'.le _),← rpow_mul hp'.le,
      show (1:ℝ)/8*d=d/8 by ring,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (rpow_nonneg hp'.le _)
    nlinarith only [mul_le_mul_of_nonneg_left hmass (rpow_nonneg (by norm_num : (0:ℝ)≤2) d)]

#print axioms vanishing
#print axioms growing
#print axioms small_rows
end Arxiv.«2501.03234».ThetaHardyMomentCutoff
