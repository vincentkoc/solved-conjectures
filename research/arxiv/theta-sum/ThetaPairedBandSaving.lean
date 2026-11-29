import ThetaPairedBandScale

/-! Power saving for signed rows on a fixed band at every sufficiently large denominator. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaPairedBandSaving
open ThetaPairedRowBand ThetaRowLabelPacking ThetaRowVariationLower ThetaPairedRowMass ThetaPairedBandScale

private lemma upper_outer {p : ℕ} (hp : 1 ≤ p) :
    (outer p : ℝ) ≤ 3*(p : ℝ)^(1/8 : ℝ) := by
  have hu : (root p : ℝ) ≤ (p : ℝ)^(1/8 : ℝ) := Nat.floor_le (by positivity)
  have h : 1 ≤ (p : ℝ)^(1/8 : ℝ) := one_le_rpow (by exact_mod_cast hp) (by norm_num)
  unfold outer
  push_cast
  linarith

private lemma small_rows {p t : ℕ} (hp : 1 ≤ p) (ht : t*t ≤ p)
    (hc : 16*(cap (outer p))^2 ≤ p) :
    (outer p : ℝ)^3*((cap (outer p) : ℝ)+1+t) ≤ 81*(p : ℝ)^(7/8 : ℝ) := by
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hz : (0 : ℝ) ≤ p := hpr.trans' zero_le_one
  have hC : (cap (outer p) : ℝ) ≤ sqrt p := le_sqrt_of_sq_le (by exact_mod_cast (by omega : (cap (outer p))^2 ≤ p))
  have ht' : (t : ℝ) ≤ sqrt p := le_sqrt_of_sq_le (by exact_mod_cast (by simpa [pow_two] using ht : t^2 ≤ p))
  have hS : 1 ≤ sqrt (p : ℝ) := by simpa using sqrt_le_sqrt hpr
  calc
    _ ≤ (3*(p : ℝ)^(1/8 : ℝ))^3*(3*sqrt p) := by
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (upper_outer hp) 3)
        (by linarith only [hC,ht',hS]) (by positivity) (by positivity)
    _ = 81*((p : ℝ)^(1/8 : ℝ))^3*((p : ℝ)^(1/2 : ℝ)) := by rw [sqrt_eq_rpow];ring
    _ = _ := by
      rw [← rpow_mul_natCast hz, mul_assoc,← rpow_add (by linarith : (0 : ℝ)<p)]
      norm_num

lemma log_budget {δ : ℝ} (hδ : 0<δ) : ∀ᶠ p : ℕ in atTop,
    ∀ t : ℕ, t*t ≤ p →
      allowance p (outer p) (inner p) t ≤ 82*(p : ℝ)^(15/16+δ) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := (tendsto_log_atTop.comp hn).eventually_ge_atTop 1
  have hpow := hn.eventually ((isLittleO_log_rpow_rpow_atTop 2 hδ).bound (by norm_num : (0:ℝ)<1/4))
  have hr := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp hn).eventually_ge_atTop 2
  filter_upwards [admissible,hlog,hpow,hr,eventually_ge_atTop 1] with p hA hL he hrp hp t ht
  change 1 ≤ log p at hL
  change 2 ≤ (p : ℝ)^(1/16 : ℝ) at hrp
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0 : ℝ)<p := zero_lt_one.trans_le hpr
  have hq := Nat.lt_floor_add_one ((p : ℝ)^(1/16 : ℝ))
  change (p : ℝ)^(1/16 : ℝ) < (inner p : ℝ)+1 at hq
  have hM : (0 : ℝ)< inner p := Nat.cast_pos.mpr hA.1
  have hd : 2/(inner p : ℝ) ≤ 4/(p : ℝ)^(1/16 : ℝ) := by
    rw [div_le_div_iff₀ hM (rpow_pos_of_pos hpos _)]
    linarith
  have hK : 0<outer p := by unfold outer;omega
  have hKp := denom_lt hK (le_refl _) hA.2
  have hH := (harmonic_le_one_add_log (outer p)).trans (add_le_add_right
    (log_le_log (Nat.cast_pos.mpr hK) (by exact_mod_cast hKp.le : (outer p : ℝ) ≤ p)) _)
  change ‖(log (p : ℝ))^(2 : ℝ)‖ ≤ (1/4)*‖(p : ℝ)^δ‖ at he
  rw [rpow_two,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (rpow_nonneg hpos.le _)] at he
  have hl2 : (harmonic (outer p) : ℝ)^2 ≤ (p : ℝ)^δ := by
    have hh : (0 : ℝ) ≤ harmonic (outer p) := by exact_mod_cast (harmonic_pos hK.ne').le
    have hsq := pow_le_pow_left₀ hh (show (harmonic (outer p) : ℝ) ≤ 2*log p by linarith only [hH,hL]) 2
    linarith only [hsq,he]
  have hmain := main_bounds (p:=p) (K:=outer p) hA.1
  have hB := mul_le_mul hd (hmain.2.trans (mul_le_mul_of_nonneg_left hl2 (by positivity))) hmain.1 (by positivity)
  have hex : (4/(p : ℝ)^(1/16 : ℝ))*((p : ℝ)/4*(p : ℝ)^δ)=(p : ℝ)^(15/16+δ) := by
    have h := rpow_sub hpos (1 : ℝ) (1/16 : ℝ)
    norm_num at h
    rw [rpow_add hpos,h]
    ring
  rw [hex] at hB
  have hsmall := small_rows hp ht hA.2
  have heq : (p : ℝ)^(7/8 : ℝ) ≤ (p : ℝ)^(15/16+δ) :=
    rpow_le_rpow_of_exponent_le hpr (by linarith only [hδ])
  unfold allowance
  linarith only [hB,hsmall,heq]

#print axioms log_budget
end Arxiv.«2501.03234».ThetaPairedBandSaving
