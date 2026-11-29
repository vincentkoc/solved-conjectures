import ThetaParabolicCylinderPressure

/-! Return discount with a harmonic cutoff depending explicitly on the denominator scale. -/
noncomputable section
open Set Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaSlowReturnParameters
open ThetaReturnTailBounds ThetaReturnLaplaceLoss ThetaDiscountedReturns ThetaParabolicCylinderPressure
open ThetaPrefixCylinderMoment ThetaPrefixWordMass

def cost : ℝ := 144*bound+1
def slope (x : ℝ) := cost/log x
def deficit (x : ℝ) := x⁻¹
def rate (x : ℝ) := slope x*deficit x
def limitDepth (x : ℝ) := ⌊x^2*log x/(2*cost)⌋₊

lemma cost_pos : 0 < cost := by
  have hb : 0 ≤ bound := by unfold bound; positivity
  unfold cost
  linarith

theorem certificate {x : ℝ} (hx : 4 ≤ x) (hl : cost ≤ log x) :
    ∀ L K : ℕ, ∀ y ∈ Icc (0 : ℝ) 1, table L K (discounted (deficit x) (rate x) y) ≤ 1 := by
  have hp : 0 < x := by linarith
  have hlog := cost_pos.trans_le hl
  have hε : 0 < slope x := div_pos cost_pos hlog
  have hd : 0 < deficit x := inv_pos.mpr hp
  have hd' : deficit x ≤ 1/4 := by unfold deficit; rw [one_div]; exact (inv_le_inv₀ hp (by norm_num)).mpr hx
  have he : slope x ≤ 1 := (div_le_one hlog).mpr hl
  have hm : (slope x*deficit x)*(⌊x⌋₊ : ℝ) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le hp.le) (mul_pos hε hd).le).trans
    simpa only [deficit,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one] using he
  have hh : log x ≤ ∑ s ∈ range ⌊x⌋₊, 1/((s : ℝ)+1) := by
    simpa [harmonic,one_div] using log_le_harmonic_floor x hp.le
  have hb : 144*bound ≤ slope x*(∑ s ∈ range ⌊x⌋₊, 1/((s : ℝ)+1)) := by
    apply (show 144*bound ≤ slope x * log x by rw [slope,div_mul_cancel₀ _ hlog.ne']; unfold cost; linarith).trans
    exact mul_le_mul_of_nonneg_left hh hε.le
  apply discount_of hε hd hd' hm
  linarith only [mul_le_mul_of_nonneg_right hb hd.le]

lemma rate_pos {x : ℝ} (hx : 1 < x) : 0 < rate x :=
  mul_pos (div_pos cost_pos (log_pos hx)) (inv_pos.mpr (zero_lt_one.trans hx))

lemma rate_le {x : ℝ} (hx : 1 ≤ x) (hl : cost ≤ log x) : rate x ≤ 1 := by
  have hlog := cost_pos.trans_le hl
  have he : slope x ≤ 1 := (div_le_one hlog).mpr hl
  have hd : deficit x ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hx)).mpr hx
  exact (mul_le_mul he hd (inv_nonneg.mpr (zero_le_one.trans hx)) zero_le_one).trans_eq (one_mul _)

theorem varying_pressure {x : ℝ} (hx : 4 ≤ x) (hl : cost ≤ log x) (K n : ℕ) :
    (∑ w : Word K n, (len (cell w))^(1-deficit x)) ≤
      (4/rate x)*exp (rate x*(n : ℝ)) := by
  have hpos : 0 < x := by linarith
  have he : 0 < slope x := div_pos cost_pos (cost_pos.trans_le hl)
  have hd : 0 < deficit x := inv_pos.mpr hpos
  have ht : deficit x ≤ 1/4 := by unfold deficit; rw [one_div]; exact (inv_le_inv₀ hpos (by norm_num)).mpr hx
  have hr := rate_pos (x := x) (by linarith)
  have hr' := rate_le (x := x) (by linarith) hl
  apply (finite_pressure he hd ht (certificate hx hl) K n).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h₁ := penalty hr.le hr'
  have h₂ : (2 : ℝ)^(1-deficit x) ≤ 2 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show 1-deficit x ≤ 1 by linarith)
  have hh := (inv_le_inv₀ (by linarith only [h₁,hr] : 0 < 1-exp (-rate x)) (half_pos hr)).mpr h₁
  exact (mul_le_mul h₂ hh (inv_nonneg.mpr (by linarith only [h₁,hr])) (by norm_num)).trans_eq (by field_simp; norm_num)

#print axioms certificate
#print axioms varying_pressure
end Arxiv.«2501.03234».ThetaSlowReturnParameters
