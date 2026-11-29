import ThetaUpperTriangleMainTerm

/-! The calibrated logarithmic threshold for the rational lower triangle. -/
namespace Arxiv.«2501.03234».ThetaCalibratedLowerTriangle
open Filter Real ThetaUpperTriangleScales ThetaUpperTriangleMainTerm ThetaReciprocalCutoff
noncomputable section

theorem loss_small {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop,loss p≤ε*log (p:ℝ) := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono
    (fun p => by change log (p:ℝ)≤1+log (p:ℝ);linarith) hl
  have hh := hL.eventually (isLittleO_log_id_atTop.bound (by positivity : 0<ε/4))
  filter_upwards [hh,hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (2/ε)] with p hp hl₁ hl₂
  change 1≤log (p:ℝ) at hl₁
  change 2/ε≤log (p:ℝ) at hl₂
  change ‖log (L p)‖≤(ε/4)*‖L p‖ at hp
  have hpos : 1≤L p := by dsimp [L];linarith
  rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg (log_nonneg hpos),abs_of_nonneg (by linarith : 0≤L p)] at hp
  rw [div_le_iff₀ hε] at hl₂
  dsimp [loss,L] at *
  nlinarith only [hp,hl₂,mul_le_mul_of_nonneg_left hl₁ hε.le]

theorem upper_ratio {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,_root_.Odd p →
    letI : Fact p.Prime := ⟨hp⟩
    |ThetaCotangentTriangle.upperTriangle p/((p:ℝ)*log p)-1/2|≤ε := by
  filter_upwards [ThetaUpperTriangleMainTerm.original,loss_small (show 0<ε/513 by positivity)]
    with p h he
  intro hp ho
  let : Fact p.Prime := ⟨hp⟩
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hl : 0<log (p:ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have H := h hp ho
  rw [ThetaCotangentTriangle.S_eq_triangles (Nat.odd_iff.mp ho),add_sub_cancel_right] at H
  rw [show ThetaCotangentTriangle.upperTriangle p/((p:ℝ)*log p)-1/2=
      (ThetaCotangentTriangle.upperTriangle p-p*log (p:ℝ)/2)/(p*log (p:ℝ)) by field_simp,
      abs_div,abs_of_pos (mul_pos hp' hl),div_le_iff₀ (mul_pos hp' hl)]
  nlinarith only [H,mul_le_mul_of_nonneg_left he hp'.le]

theorem critical {α : ℝ} (ha : 3/4<α) (ha' : α<1)
    (H : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → 65*π^2*loss p≤centered α p)
    (n : ℕ) : type_of% (conjecture_4_4 n) := by
  filter_upwards [rational ha ha',H,loss_top.eventually_gt_atTop (n:ℝ)] with p he hR hL
  intro hp ho
  have hp' := (Nat.cast_pos.mpr hp.pos : 0<(p:ℝ))
  have h := (abs_le.mp (he hp ho)).1
  have hB := mul_le_mul_of_nonneg_left (hR hp ho) (show 0≤8/π^2 by positivity)
  have e : 8/π^2*(65*π^2*loss p)=520*loss p := by field_simp;ring
  rw [e] at hB
  have ho' : (n:ℝ)<(S p:ℝ)/p := by linarith only [hB,h,hL,Nat.cast_nonneg n (α:=ℝ)]
  exact_mod_cast (lt_div_iff₀ hp').mp ho'

theorem logarithmic {α b : ℝ} (ha : 3/4<α) (ha' : α<1) (hb : b<π^2/16)
    (H : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
      -b*log (p:ℝ)≤(rationalPrefix p (cutoff p α):ℝ))
    (n : ℕ) : type_of% (conjecture_4_4 n) := by
  apply critical ha ha' _ n
  have hden : 0<65*π^2 := by positivity
  have hε : 0<(π^2/16-b)/(65*π^2) := div_pos (sub_pos.mpr hb) hden
  filter_upwards [loss_small hε,H] with p hh h
  intro hp ho
  have hz := mul_le_mul_of_nonneg_left hh hden.le
  rw [show 65*π^2*((π^2/16-b)/(65*π^2)*log (p:ℝ))=(π^2/16-b)*log p by field_simp] at hz
  dsimp [centered];linarith only [hz,h hp ho]

theorem obstruction {α : ℝ} (ha : 3/4<α) (ha' : α<1) (n : ℕ) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → S p≤(n:ℤ)*p →
    (rationalPrefix p (cutoff p α):ℝ)≤ -(π^2/16)*log p+(π^2/8)*(n+514*loss p) := by
  filter_upwards [rational ha ha'] with p h
  intro hp ho hS
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h₁ := (abs_le.mp (h hp ho)).1
  have hs : (S p:ℝ)/p≤n := (div_le_iff₀ hp').mpr (by exact_mod_cast hS)
  have h₂ : 8/π^2*centered α p≤n+514*loss p := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0≤π^2/8 by positivity)
  rw [show π^2/8*(8/π^2*centered α p)=centered α p by field_simp] at h₃
  dsimp [centered] at h₃
  linarith

#print axioms loss_small
#print axioms upper_ratio
#print axioms critical
#print axioms logarithmic
#print axioms obstruction
end
end Arxiv.«2501.03234».ThetaCalibratedLowerTriangle
