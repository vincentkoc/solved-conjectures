import ThetaUpperTriangleScales
import ThetaUpperTriangleDivisorBound

/-! The upper cotangent triangle supplies the full half-logarithmic main term at every prime. -/
namespace Arxiv.«2501.03234».ThetaUpperTriangleMainTerm
open Finset Filter Real ThetaUpperTriangleScales ThetaDivisibleDiagonal ThetaCotangentTriangle ThetaReciprocalCutoff
noncomputable section

def loss (p : ℕ) := 1+log (L p)

theorem loss_top : Tendsto loss atTop atTop := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ : Tendsto L atTop atTop := tendsto_atTop_mono (fun p => by change log (p:ℝ)≤1+log (p:ℝ);linarith) hl
  exact tendsto_atTop_mono (fun p => by change log (L p)≤1+log (L p);linarith) (tendsto_log_atTop.comp h₁)

theorem diagonal_error : ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,_root_.Odd p →
    letI : Fact p.Prime := ⟨hp⟩
    |upperTriangle p-divisibleDiagonal p|≤512*(p:ℝ)*loss p := by
  filter_upwards [choices] with p h
  intro hp ho
  let : Fact p.Prime := ⟨hp⟩
  have hU := ThetaUpperTriangleDivisorBound.finite (Nat.odd_iff.mp ho) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  have he := mul_le_mul_of_nonneg_left h.2.2.2.2.2 (Nat.cast_nonneg p (α:=ℝ))
  dsimp [loss]
  linarith only [hU,he]

theorem original : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    |(S p:ℝ)-lowerTriangle p-(p:ℝ)*log p/2|≤513*(p:ℝ)*loss p := by
  obtain ⟨C,hC,hD⟩ := divisibleDiagonal_asymptotic
  filter_upwards [diagonal_error,loss_top.eventually_ge_atTop C] with p h hC'
  intro hp ho
  let : Fact p.Prime := ⟨hp⟩
  rw [S_eq_triangles (Nat.odd_iff.mp ho),add_sub_cancel_right]
  apply (abs_sub_le (upperTriangle p) (divisibleDiagonal p) _).trans
  have hz := mul_le_mul_of_nonneg_left hC' (Nat.cast_nonneg p (α:=ℝ))
  linarith only [h hp ho,hD p hp.pos,hz]

def centered (α : ℝ) (p : ℕ) :=
  (rationalPrefix p (cutoff p α):ℝ)+(π^2/16)*log p

theorem rational {α : ℝ} (ha : 3/4<α) (ha' : α<1) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    |(S p:ℝ)/p-(8/π^2)*centered α p|≤514*loss p := by
  have hcut := (cutoffError_isLittleO ha ha').bound (by norm_num : (0:ℝ)<1)
  rw [eventually_inf_principal] at hcut
  filter_upwards [original,hcut,loss_top.eventually_ge_atTop 1] with p h hR hl
  intro hp ho
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have he := hR hp
  simp only [norm_eq_abs,abs_of_nonneg hp'.le,one_mul,cutoffError] at he
  have h₁ := h hp ho
  have hdiff : (S p:ℝ)/p-(8/π^2)*centered α p=
      (((S p:ℝ)-lowerTriangle p-p*log (p:ℝ)/2)+(lowerTriangle p-(8*p/π^2)*(rationalPrefix p (cutoff p α):ℝ)))/p := by
    unfold centered;field_simp;ring
  rw [hdiff,abs_div,abs_of_pos hp',div_le_iff₀ hp']
  apply (abs_add_le ..).trans
  nlinarith only [h₁,he,mul_le_mul_of_nonneg_left hl hp'.le]

#print axioms loss_top
#print axioms diagonal_error
#print axioms original
#print axioms rational
end
end Arxiv.«2501.03234».ThetaUpperTriangleMainTerm
