import ThetaDiagonalThirdTerm
import ThetaDiagonalMomentMass
import ThetaFullProfileError
import ThetaDiagonalOuterDeficit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Sign and an absolute gap for the third-order diagonal correction. -/
namespace Arxiv.«2501.03234».ThetaDiagonalThirdSign
open Filter Set Finset Real MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile ThetaDiagonalOuterDeficit
open ThetaDiagonalThirdTerm ThetaDivisibleDiagonal ThetaDiagonalConstant
open scoped Topology
noncomputable section

theorem defect_integrable : IntegrableOn defect (Ioi 0) := by
  obtain ⟨A,hA,H⟩ := ThetaDiagonalDefectBounds.sampled
  apply ThetaImproperMidpoints.integrable_limit hA.le (fun _ hx => continuous_defect hx)
  intro p k hp
  have h := H p (2*k+1) hp (by omega);push_cast at h;exact h

theorem sign_identity : IntegrableOn loss (Ioi 0) ∧ nextConstant= -(∫ x in Ioi 0,loss x) := by
  have he := ThetaFullProfileError.integrable
  have hd : IntegrableOn (fun x => error (2*x)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff error 0 (by norm_num : (0:ℝ)<2)).mpr
    simpa using he
  have hr : IntegrableOn (fun x => error x-2*error (2*x)) (Ioi 0) := he.sub (hd.const_mul 2)
  have hrep {x : ℝ} (hx : 0<x) : loss x=(error x-2*error (2*x))-defect x := by
    rw [identity hx];unfold loss;ring
  have hl : IntegrableOn loss (Ioi 0) :=
    IntegrableOn.congr_fun (hr.sub defect_integrable) (fun x hx => (hrep hx).symm) measurableSet_Ioi
  refine ⟨hl,?_⟩
  have hdil := integral_comp_mul_left_Ioi' error 0 (by norm_num : (0:ℝ)<2)
  simp only [smul_eq_mul,mul_zero] at hdil
  unfold nextConstant;rw [integral_Ici_eq_integral_Ioi]
  have hsum : (∫ x in Ioi 0,loss x)=∫ x in Ioi 0,(error x-2*error (2*x))-defect x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => hrep hx)
  rw [hsum,integral_sub hr defect_integrable,integral_sub he (hd.const_mul 2),integral_const_mul,hdil]
  ring

theorem negative : nextConstant≤ -(1/480:ℝ) := by
  obtain ⟨hl,he⟩ := sign_identity
  let I := Set.Icc (2/3:ℝ) (3/4)
  have hs : I⊆Ioi (0:ℝ) := fun x hx => by change 0<x;linarith only [hx.1]
  have h₀ := setIntegral_mono_set hl (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact loss_nonneg hx) (ae_of_all _ (fun x hx => hs hx))
  have h₁ : (∫ _x in I,(1/40:ℝ))≤∫ x in I,loss x := by
    apply setIntegral_mono_on (integrableOn_const (by dsimp [I];rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)) (hl.mono_set hs) measurableSet_Icc
    intro x hx;exact lower hx
  dsimp only [I] at h₁
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul] at h₁
  change (∫ x in Set.Icc (2/3:ℝ) (3/4),loss x)≤∫ x in Set.Ioi 0,loss x at h₀
  rw [he];linarith only [h₁,h₀]

theorem eventual : ∀ᶠ p : ℕ in atTop,divisibleDiagonal p+1/1000<(p:ℝ)*log p/2+diagonalConstant*p := by
  have h := ThetaDiagonalThirdTerm.original.eventually_lt_const (show nextConstant< -(1/1000:ℝ) by linarith only [negative])
  filter_upwards [h] with p hp
  change divisibleDiagonal p-p*log (p:ℝ)/2-diagonalConstant*p< -(1/1000:ℝ) at hp
  linarith

theorem range : -(π^2*log 2/16)≤nextConstant ∧ nextConstant≤ -(π^2*log 2/24) := by
  have he := sign_identity.2
  obtain ⟨hl,hu⟩ := ThetaDiagonalMomentMass.total
  rw [he]
  exact ⟨neg_le_neg hu,neg_le_neg hl⟩

theorem eventual_gap : ∀ᶠ p : ℕ in atTop,
    1/4<(p:ℝ)*log p/2+diagonalConstant*p-divisibleDiagonal p ∧
    (p:ℝ)*log p/2+diagonalConstant*p-divisibleDiagonal p<1/2 := by
  have hl : (1:ℝ)/4<π^2*log 2/24 := by
    have hπ : (3:ℝ)^2<π^2 := pow_lt_pow_left₀ pi_gt_three (by norm_num) (by decide)
    nlinarith only [mul_lt_mul_of_pos_right hπ (log_pos (by norm_num : (1:ℝ)<2)),log_two_gt_d9]
  have hu : π^2*log 2/16<(1:ℝ)/2 := by
    have hπ : π^2<(3.2:ℝ)^2 := pow_lt_pow_left₀ (by linarith only [pi_lt_d2]) pi_pos.le (by decide)
    nlinarith only [mul_lt_mul_of_pos_right hπ (log_pos (by norm_num : (1:ℝ)<2)),log_two_lt_d9]
  have H₁ := ThetaDiagonalThirdTerm.original.eventually_lt_const (range.2.trans_lt (neg_lt_neg hl))
  have H₂ := ThetaDiagonalThirdTerm.original.eventually_const_lt ((neg_lt_neg hu).trans_le range.1)
  filter_upwards [H₁,H₂] with p hp hq
  change divisibleDiagonal p-p*log (p:ℝ)/2-diagonalConstant*p< -(1/4:ℝ) at hp
  change -(1/2:ℝ)<divisibleDiagonal p-p*log (p:ℝ)/2-diagonalConstant*p at hq
  constructor <;> linarith

#print axioms range
#print axioms eventual_gap
#print axioms sign_identity
#print axioms negative
#print axioms eventual
end
end Arxiv.«2501.03234».ThetaDiagonalThirdSign
