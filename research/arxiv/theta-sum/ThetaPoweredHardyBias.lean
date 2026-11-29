import ThetaHardyPowerTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Lower bound for the signed-power coefficient at exponents approaching one from above. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaPoweredHardyBias
open ThetaHardyPowerTail ThetaSignedExtremeSpectrum ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection
open ThetaExtremeHardyBias ThetaExtremeHardySigns ThetaSignedHardyPower ThetaExtremeHardyLabels
open ThetaRowLabelPacking (cap)

def coefficient (H : ℕ) (d : ℝ) := ∑ z ∈ labels H, plus z*weight z^(1+d)
def anchor (H : ℕ) (d : ℝ) := ∑ z ∈ (labels H).filter (fun z => z.2=1), weight z^(1+d)
def depth (H : ℕ) : ℝ := (harmonic H : ℝ)⁻¹

theorem reflect {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H)
    (neg : Bool) (hr : regular p H neg) (d : ℝ) :
    model p H d = if neg then 2*anchor H d-coefficient H d else coefficient H d := by
  cases neg with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    apply sum_congr rfl
    rintro ⟨u,b⟩ hz
    rw [source_sign hp hH hz false hr]
    simp
  | true =>
    simp only [if_true]
    unfold anchor coefficient model
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    rintro ⟨u,b⟩ hz
    rw [source_sign hp hH hz true hr]
    by_cases hb : b=1 <;> simp [hb,plus]
    ring

lemma paired_sum (H : ℕ) {d : ℝ} (hd : 0≤d) :
    coefficient H d = ∑ z ∈ labels H, paired z*weight z^d := by
  let f (z : ℕ × ℕ) : ℝ := weight z^(1+d)
  have he : (∑ z ∈ labels H, plus z.swap*f z) = ∑ z ∈ labels H, plus z*f z := by
    apply sum_nbij' Prod.swap Prod.swap (fun _ h => swap_mem h) (fun _ h => swap_mem h)
      (by simp) (by simp)
    rintro ⟨u,b⟩ _
    simp [f,weight,mul_comm]
  unfold coefficient
  have hpair (z : ℕ × ℕ) : paired z*weight z^d=(plus z*f z+plus z.swap*f z)/2 := by
    unfold paired f
    rw [add_comm 1 d,rpow_add_one' (weight_nonneg _) (by linarith : d+1≠0)]
    ring
  simp_rw [hpair]
  rw [← sum_div,sum_add_distrib,he]
  change _ = ((_)+(_))/2
  ring

lemma local_power {H : ℕ} {z : ℕ × ℕ} (hz : z ∈ labels H) : 1/3 ≤ weight z ^ depth H := by
  obtain ⟨u,b⟩ := z
  obtain ⟨hu,hb,_,_,_,hq⟩ := spec.mp hz
  have hH : 0<H := hu.1.trans hu.2
  have hh : 0<(harmonic H : ℝ) := by exact_mod_cast harmonic_pos hH.ne'
  have hprod : (0:ℝ)<(u*b : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hu.1 hb.1)
  have hl := log_le_log hprod (by exact_mod_cast hq : (↑(u*b : ℕ) : ℝ) ≤ H)
  have hlog := log_le_log (Nat.cast_pos.mpr hH : (0:ℝ)<H) (show (H : ℝ) ≤ H+1 by linarith)
  have hmain : log (↑(u*b : ℕ) : ℝ) / (harmonic H : ℝ) ≤ 1 := (div_le_one hh).mpr
    ((hl.trans hlog).trans (by simpa using log_add_one_le_harmonic H))
  have hpow : (↑(u*b : ℕ) : ℝ)^depth H ≤ 3 := by
    rw [rpow_def_of_pos hprod]
    apply le_trans (exp_le_exp.mpr (by simpa [depth,div_eq_mul_inv] using hmain)) exp_one_lt_three.le
  change 1/3 ≤ (1/(↑(u*b : ℕ) : ℝ))^depth H
  simp only [one_div,inv_rpow hprod.le]
  exact inv_anti₀ (rpow_pos_of_pos hprod _) hpow

theorem large_coefficient {L H : ℕ} (hL : 8≤(harmonic L : ℝ)) (hH : cap (2*L+1) ≤ H) :
    (harmonic L : ℝ)^2/144 ≤ coefficient H (depth (cap (2*L+1))) := by
  let J := cap (2*L+1)
  have hJ : 0<J := ThetaRowLabelPacking.cap_pos (by omega)
  have hd : 0≤depth J := inv_nonneg.mpr (by exact_mod_cast (harmonic_pos hJ.ne').le)
  rw [paired_sum H hd]
  have hlow := lower hL
  rw [sum_paired] at hlow
  have hr : (∑ z ∈ labels J, paired z)/3 ≤ ∑ z ∈ labels H, paired z*weight z^depth J := by
    rw [sum_div]
    apply (sum_le_sum (g:=fun z => paired z*weight z^depth J) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (grow_labels hH) (fun z hz _ =>
        mul_nonneg (nonneg hz) (rpow_nonneg (weight_nonneg _) _)))
    intro z hz
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left (local_power hz) (nonneg hz)
  change (harmonic L : ℝ)^2/48 ≤ ∑ z ∈ labels J, paired z at hlow
  linarith only [hlow,hr]

#print axioms reflect
#print axioms large_coefficient
end Arxiv.«2501.03234».ThetaPoweredHardyBias
