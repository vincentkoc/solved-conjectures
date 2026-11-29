import ThetaParabolicCylinderPressure
import ThetaLogarithmicDepthBudget
import ThetaFractionalGridMargin

/-! Polynomially small grid margins uniformly up to any fixed multiple of log p. -/
noncomputable section
open Set Filter Topology Finset Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaArbitraryLogBudget
open ThetaPrefixWordMass ThetaPrefixCylinderMoment ThetaLogarithmicDepthBudget ThetaParabolicCylinderPressure

def small (D η : ℝ) (p : ℕ) : ℝ := D/(p : ℝ)^η
def price (D η : ℝ) (p : ℕ) : ℝ := 1/(2*(p : ℝ))+small D η p

theorem choose (c : ℝ) (hc : 0 < c) : ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ p : ℕ, 1 < p → ∀ n ≤ scale c p, ∃ δ V : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧
      (∀ K : ℕ, (∑ w : Word K n, (len (cell w))^(1-δ)) ≤ V) ∧
        (2/(p : ℝ))^δ*V ≤ small D η p := by
  let ε := 1/(2*c)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ,hd,ht,C,hC,hm⟩ := pressure ε hε
  refine ⟨δ/2,(2 : ℝ)^δ*C,by positivity,by positivity,?_⟩
  intro p hp n hn
  have hr : (1 : ℝ)<p := by exact_mod_cast hp
  have hy := zero_lt_one.trans hr
  have ht' : (n : ℝ) ≤ c*log p := (Nat.cast_le.mpr hn).trans (Nat.floor_le (mul_pos hc (log_pos hr)).le)
  have he : (ε*δ)*(n : ℝ) ≤ (log p)*(δ/2) := by
    have h := mul_le_mul_of_nonneg_left ht' (mul_pos hε hd).le
    apply h.trans_eq
    dsimp [ε]
    field_simp
  refine ⟨δ,C*exp ((ε*δ)*(n : ℝ)),hd.le,by linarith,fun K => hm K n,?_⟩
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) hC.le)
    (show 0 ≤ (2/(p : ℝ))^δ by positivity)).trans_eq
  unfold small
  rw [div_rpow (by norm_num) hy.le, rpow_def_of_pos hy, rpow_def_of_pos hy]
  rw [show (log (p : ℝ))*δ = (log p*(δ/2))+(log p*(δ/2)) by ring,exp_add]
  field_simp

theorem vanishes {c D η : ℝ} (hc : 0 < c) (hD : 0 < D) (hη : 0 < η) :
    Tendsto (fun p : ℕ => (scale c p : ℝ)*price D η p) atTop (𝓝 0) := by
  have lin := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ)<1)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (c/2)
  have rem := ((isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (c*D)
  have h := lin.add rem
  simp only [mul_zero,add_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun p => by unfold price small; positivity) _ h
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with p hp
  have hr : (1 : ℝ) < p := by exact_mod_cast hp
  have h₁ := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hc (log_pos hr)).le)
    (show 0 ≤ price D η p by unfold price small; positivity)
  apply h₁.trans_eq
  simp only [Function.comp_apply,price,small,rpow_one]
  ring

#print axioms choose
#print axioms vanishes
end Arxiv.«2501.03234».ThetaArbitraryLogBudget
