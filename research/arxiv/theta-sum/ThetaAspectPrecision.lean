import ThetaAspectPowerBudget
import ThetaAspectIntegerRectangle

/-! Uniform accuracy for all geometric windows at the unconditionally available exponents. -/
namespace Arxiv.«2501.03234».ThetaAspectPrecision
open Real Filter ThetaAspectPowerBudget ThetaAspectUniformApproximation ThetaAspectRationalRectangle
open ThetaContractedThetaRows ThetaRectangleScales ThetaReciprocalCutoff ThetaAspectIntegerRectangle
noncomputable section

def approx (p Y : ℕ) (t : ℝ) := (evaluate p Y (cutoff p (3/4+t)) (cutoff p t) (p^2):ℝ)/(p:ℝ)^2

theorem rational_error {t η : ℝ} (ht : 0<t) (ht' : t≤1/6) (hη : 0<η) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → ∀ Y : ℕ,0<Y →
    |residual p Y (cutoff p (3/4+t)) (cutoff p t)|≤28*(p:ℝ)^(-t+η) := by
  filter_upwards [losses (show 0<η/3 by linarith)] with p hl
  intro hp ho Y hY
  let : Fact p.Prime := ⟨hp⟩
  have h := power (e:=3/4) (a:=3/4+t) (b:=t) (s:=η/3) (Nat.odd_iff.mp ho) hY
    (by linarith) (by linarith) ht.le (by linarith) hl.1 hl.2 (fun x y hy => kloosterman_bound x y hy)
  rw [show (3/4:ℝ)+3*(η/3)-(3/4+t)= -t+η by ring,show 3*(η/3)-t= -t+η by ring] at h
  have hthird : (p:ℝ)^(2*(3/4+t)+η/3-2)≤(p:ℝ)^(-t+η) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith only [ht',hη])
  linarith only [h,hthird]

theorem integer_error {t η : ℝ} (ht : 0<t) (ht' : t≤1/6) (hη : 0<η) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → ∀ Y : ℕ,0<Y →
    |retained p Y/p-8/π^2*approx p Y t|≤29*(p:ℝ)^(-t+η) := by
  filter_upwards [rational_error ht ht' hη] with p H
  intro hp ho Y hY
  let a := 3/4+t
  let J := cutoff p a
  let K := cutoff p t
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h1 : 1≤(p:ℝ) := by exact_mod_cast hp.one_le
  have hc := cells hp.one_lt (a:=a) (b:=t) (by dsimp [a];linarith) (by dsimp [a];linarith)
    ht.le (by linarith)
  have hr := rounding p Y J K (Q:=p^2) (pow_pos hp.pos 2)
  push_cast at hc hr
  change |(rational p Y J K:ℝ)-approx p Y t|≤(J:ℝ)*K/(p:ℝ)^2 at hr
  have hquant : (J:ℝ)*K/(p:ℝ)^2≤(p:ℝ)^(-t+η) := by
    apply (div_le_div_of_nonneg_right hc (sq_nonneg _)).trans
    rw [show (p:ℝ)^2=(p:ℝ)^(2:ℝ) by norm_num,←rpow_sub hp']
    apply rpow_le_rpow_of_exponent_le h1
    dsimp [a];linarith
  have hd : 0≤8/π^2 := by positivity
  have he : 8/π^2≤1 := by rw [div_le_one (by positivity)];nlinarith only [pi_gt_three,sq_nonneg (π-3)]
  have hround := (mul_le_mul_of_nonneg_left (hr.trans hquant) hd).trans
    (mul_le_of_le_one_left (rpow_nonneg hp'.le _) he)
  rw [←abs_of_nonneg hd,←abs_mul] at hround
  have hb := H hp ho Y hY
  change |retained p Y/p-8/π^2*(rational p Y J K:ℝ)|≤_ at hb
  have hadd := (abs_add_le (retained p Y/p-8/π^2*(rational p Y J K:ℝ))
    (8/π^2*((rational p Y J K:ℝ)-approx p Y t))).trans (add_le_add hb hround)
  calc
    _ = |(retained p Y/p-8/π^2*(rational p Y J K:ℝ))+8/π^2*((rational p Y J K:ℝ)-approx p Y t)| := by congr 1;ring
    _ ≤ _ := hadd.trans_eq (by ring)

#print axioms rational_error
#print axioms integer_error
end
end Arxiv.«2501.03234».ThetaAspectPrecision
