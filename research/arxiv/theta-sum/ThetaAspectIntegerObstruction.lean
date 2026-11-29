import ThetaAspectNaturalCutoffs
import ThetaSeparatedTriangleObstruction

/-! A computable sublinear-size integer witness for a small value of the original theta sum. -/
namespace Arxiv.«2501.03234».ThetaAspectIntegerObstruction
open Real Filter ThetaAspectNaturalCutoffs ThetaAspectIntegerRectangle ThetaAspectPrecision
open ThetaContractedThetaRows ThetaTriangleAspectScale
def witness (p : ℕ) : ℤ := evaluate p (aspect p) (radius p 27 32) (radius p 3 32) (p^2)
noncomputable section

theorem cells {p : ℕ} (hp : 1<p) :
    ((radius p 27 32*radius p 3 32:ℕ):ℝ)≤(p:ℝ)^(15/16:ℝ) := by
  rw [radius_eq _ _ (by decide),radius_eq _ _ (by decide)]
  norm_num only [Nat.cast_ofNat]
  convert ThetaRectangleScales.cells hp (a:=27/32) (b:=3/32) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 2;norm_num

theorem quotient (p : ℕ) :
    approx p (aspect p) (3/32)=(witness p:ℝ)/(p:ℝ)^2 := by
  unfold approx witness
  rw [radius_eq _ _ (by decide),radius_eq _ _ (by decide)]
  norm_num

theorem model {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
      |(S p:ℝ)/p-log (p:ℝ)/2-8/π^2*((witness p:ℝ)/(p:ℝ)^2)|≤(1/8+ε)*log p := by
  have logtop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ThetaSeparatedTriangleObstruction.uniform (by norm_num : (0:ℝ)≤1/32) (half_pos he),
    integer_error (t:=3/32) (η:=3/64) (by norm_num) (by norm_num) (by norm_num),
    logtop.eventually_ge_atTop (29/(ε/2))] with p H hI hl
  intro hp ho
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h1 : 1≤(p:ℝ) := by exact_mod_cast hp.one_le
  have h := H hp ho (aspect p) (aspect_pos p) (aspect_le hp.pos)
  norm_num only [show (128:ℝ)*(1/32)^2=1/8 by norm_num] at h
  have ha : |(S p:ℝ)/p-log (p:ℝ)/2-retained p (aspect p)/p|≤(1/8+ε/2)*log p := by
    rw [show (S p:ℝ)/p-log (p:ℝ)/2-retained p (aspect p)/p =
      ((S p:ℝ)-retained p (aspect p)-p*log (p:ℝ)/2)/p by field_simp;ring,
      abs_div,abs_of_pos hp',div_le_iff₀ hp']
    exact h.trans_eq (by ring)
  have hb := hI hp ho (aspect p) (aspect_pos p)
  rw [quotient] at hb
  have hsmall : (p:ℝ)^(-(3/32:ℝ)+3/64)≤1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hbudget : 29≤(ε/2)*log (p:ℝ) := by
    change 29/(ε/2)≤log (p:ℝ) at hl
    have h₀ := (div_le_iff₀ (half_pos he)).mp hl
    linarith only [h₀]
  have hround : |retained p (aspect p)/p-8/π^2*((witness p:ℝ)/(p:ℝ)^2)|≤(ε/2)*log (p:ℝ) :=
    hb.trans ((mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤29)).trans
      (by simpa only [mul_one] using hbudget))
  exact (abs_sub_le ((S p:ℝ)/p-log (p:ℝ)/2) (retained p (aspect p)/p) _).trans
    ((add_le_add ha hround).trans_eq (by ring))


theorem small : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    (S p:ℝ)≤1/100*p*log (p:ℝ) → (witness p:ℝ)< -π^2*(p:ℝ)^2*log p/24 := by
  filter_upwards [model (ε:=1/100) (by norm_num)] with p H
  intro hp ho hs
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hl : 0<log (p:ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have hS : (S p:ℝ)/p≤1/100*log (p:ℝ) := (div_le_iff₀ hp').mpr (hs.trans_eq (by ring))
  have h := (abs_le.mp (H hp ho)).1
  have hW : 8/π^2*((witness p:ℝ)/(p:ℝ)^2)< -log (p:ℝ)/3 := by linarith only [h,hS,hl]
  calc (witness p:ℝ) = (8/π^2*((witness p:ℝ)/(p:ℝ)^2))*(π^2/8*(p:ℝ)^2) := by field_simp
       _ < (-log (p:ℝ)/3)*(π^2/8*(p:ℝ)^2) := mul_lt_mul_of_pos_right hW (by positivity)
       _ = _ := by ring

theorem growth (H : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    -π^2*(p:ℝ)^2*log p/24≤(witness p:ℝ)) (n : ℕ) : type_of% (conjecture_4_4 n) := by
  have logtop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small,H,logtop.eventually_gt_atTop (100*(n:ℝ))] with p hs hW hl
  intro hp ho
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h₀ : 1/100*p*log (p:ℝ)<(S p:ℝ) := lt_of_not_ge (fun h => (hs hp ho h).not_ge (hW hp ho))
  change 100*(n:ℝ)<log (p:ℝ) at hl
  have h₁ := mul_lt_mul_of_pos_right hl hp'
  exact_mod_cast (show (n:ℝ)*(p:ℝ)<(S p:ℝ) by linarith only [h₀,h₁])

#print axioms small
#print axioms growth

#print axioms cells
#print axioms quotient
#print axioms model
end
end Arxiv.«2501.03234».ThetaAspectIntegerObstruction
