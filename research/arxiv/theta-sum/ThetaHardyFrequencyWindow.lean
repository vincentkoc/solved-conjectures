import ThetaHardyPrimeDamping

/-! A fixed-ratio prime interval for every large Fourier frequency. -/
noncomputable section
open Real Filter
namespace Arxiv.«2501.03234».ThetaHardyFrequencyWindow
open ThetaHardyOrbitDisplacement ThetaHardyFlipTerms

def radius (d t : ℝ) := ⌈(2*budget d*t)^((1+d)⁻¹)⌉₊
def minimum (d : ℝ) := (16^(1+d)*(2*budget d))⁻¹

lemma minimum_pos (d : ℝ) : 0< minimum d := by
  unfold minimum
  have B : 0<budget d := by linarith only [two_le d]
  positivity

lemma grows {d : ℝ} (hd : 0<d) : Tendsto (radius d) atTop atTop := by
  have b : 0<2*budget d := by linarith only [two_le d]
  exact tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by positivity : 0<(1+d)⁻¹)).comp
    (tendsto_id.const_mul_atTop b))

theorem window {d t : ℝ} (hd : 0<d) (ht : 1≤t) {p : ℕ}
    (lo : radius d t≤p) (hi : p≤8*radius d t) :
    minimum d≤t*scale p d ∧ 2*budget d*(t*scale p d)≤π ∧ scale p d≤1/t := by
  let s := 1+d
  let B := 2*budget d
  let u := (B*t)^s⁻¹
  have sp : 0< s := by dsimp [s];linarith
  have B1 : 1≤B := by dsimp [B];linarith only [two_le d]
  have Bp : 0<B := by linarith
  have tp : 0<t := by linarith
  have BT : 1≤B*t := one_le_mul_of_one_le_of_one_le B1 ht
  have root : 1≤u := one_le_rpow BT (inv_nonneg.mpr sp.le)
  have powU : u^s=B*t := by
    dsimp only [u]
    rw [←rpow_mul (by positivity),inv_mul_cancel₀ sp.ne',rpow_one]
  have uL : u≤(p:ℝ) := (Nat.le_ceil u).trans (by exact_mod_cast lo)
  have ceilU := Nat.ceil_lt_add_one (by linarith : 0≤u)
  have pU : (p:ℝ)≤16*u := by
    have H : (p:ℝ)≤8*(⌈u⌉₊:ℝ) := by exact_mod_cast hi
    linarith
  have low := rpow_le_rpow (by linarith : 0≤u) uL sp.le
  have up := rpow_le_rpow (Nat.cast_nonneg p) pU sp.le
  rw [powU] at low
  rw [mul_rpow (by norm_num : (0:ℝ)≤16) (by linarith),powU] at up
  have pp : 0<(p:ℝ) := by linarith
  have powp : 0<(p:ℝ)^s := rpow_pos_of_pos pp s
  have fac : 0<(16:ℝ)^s := by positivity
  change (16^s*B)⁻¹≤t*((1/(p:ℝ))^s) ∧ B*(t*((1/(p:ℝ))^s))≤π ∧ (1/(p:ℝ))^s≤1/t
  rw [div_rpow zero_le_one pp.le,one_rpow]
  simp only [mul_one_div]
  refine ⟨?_,?_,?_⟩
  · rw [inv_eq_one_div,div_le_div_iff₀ (mul_pos fac Bp) powp]
    linarith only [up]
  · have cap : B*(t/(p:ℝ)^s)≤1 := by rw [←mul_div_assoc,div_le_one powp];exact low
    exact cap.trans (by linarith only [Real.pi_gt_three])
  · exact one_div_le_one_div_of_le tp ((le_mul_of_one_le_left tp.le B1).trans low)

lemma radius_power {d t : ℝ} (hd : 0<d) (ht : 1≤t) : t≤(radius d t:ℝ)^(1+d) := by
  have B1 : 1≤2*budget d := by linarith only [two_le d]
  have pos : 0≤2*budget d*t := mul_nonneg (by linarith) (by linarith)
  let u := (2*budget d*t)^((1+d)⁻¹)
  have H := rpow_le_rpow (show 0≤u from rpow_nonneg pos _) (Nat.le_ceil u) (show 0≤1+d by linarith)
  dsimp only [u] at H
  rw [←rpow_mul pos,inv_mul_cancel₀ (by linarith : 1+d≠0),rpow_one] at H
  exact (le_mul_of_one_le_left (by linarith) B1).trans H

#print axioms window
end Arxiv.«2501.03234».ThetaHardyFrequencyWindow
