import ThetaContractedTriangleBound
import ThetaUpperTriangleMainTerm

/-! A uniform error bound depending on the aspect ratio of the retained geometric triangle. -/
namespace Arxiv.«2501.03234».ThetaContractedTriangleError
open Finset Filter Real ThetaContractedThetaRows ThetaDivisibleDiagonal ThetaUpperTriangleScales
open ThetaUpperTriangleMainTerm
noncomputable section

def cost (p Y : ℕ) := (2+log (Y:ℝ))*(512*loss p+128*log (Y:ℝ))

theorem diagonal : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → ∀ Y : ℕ,0<Y →
    Y*radius p≤p/2 → |(S p:ℝ)-retained p Y-divisibleDiagonal p|≤p*cost p Y := by
  filter_upwards [choices] with p h
  intro hp ho Y hY hfit
  let : Fact p.Prime := ⟨hp⟩
  let H := Y*radius p
  let y := Y^2*budget p
  have hY' : 0<(Y:ℝ) := Nat.cast_pos.mpr hY
  have hy : 0<y := Nat.mul_pos (pow_pos hY 2) h.2.2.1
  have hb : 0<(budget p:ℝ) := Nat.cast_pos.mpr h.2.2.1
  have ht : 0≤log (Y:ℝ) := log_nonneg (by exact_mod_cast hY)
  have hr : 0<(radius p:ℝ) := Nat.cast_pos.mpr h.1
  have hey : log (y:ℝ)=2*log (Y:ℝ)+log (budget p:ℝ) := by
    dsimp [y];push_cast
    rw [log_mul (pow_pos hY' 2).ne' hb.ne',log_pow];norm_num
  have hBy : 16*(H:ℝ)^2*log (p:ℝ)≤(y:ℝ) := by
    dsimp [y,H];push_cast
    nlinarith only [mul_le_mul_of_nonneg_left h.2.2.2.2.1 (sq_nonneg (Y:ℝ))]
  have he := ThetaContractedTriangleBound.finite (Y:=Y) (H:=H) (y:=y) (Nat.odd_iff.mp ho)
    hY (Nat.mul_pos hY h.1) hfit hy (by rw [hey];linarith only [ht,h.2.2.2.1]) hBy
  let d := 8*(1+log (p:ℝ))^2/(radius p:ℝ)
  have hd : 0≤d := by dsimp [d];positivity
  have hc : 8*(Y:ℝ)*(1+log (p:ℝ))^2/H=d := by
    dsimp [H,d];push_cast;field_simp
  rw [hc,hey] at he
  apply he.trans
  rw [mul_assoc 2 (p:ℝ),mul_left_comm 2 (p:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hB : 2*(2+32*log (budget p:ℝ)+d)≤512*loss p := h.2.2.2.2.2
  have ht' : 0≤2+log (Y:ℝ) := by linarith only [ht]
  dsimp [cost]
  nlinarith only [mul_le_mul_of_nonneg_left hB ht',mul_nonneg hd ht,hd]

theorem original : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → ∀ Y : ℕ,0<Y →
    Y*radius p≤p/2 → |(S p:ℝ)-retained p Y-p*log (p:ℝ)/2|≤
      p*((2+log (Y:ℝ))*(513*loss p+128*log (Y:ℝ))) := by
  obtain ⟨C,hC,hD⟩ := divisibleDiagonal_asymptotic
  filter_upwards [diagonal,loss_top.eventually_ge_atTop C] with p h hL
  intro hp ho Y hY hfit
  have ht : 0≤log (Y:ℝ) := log_nonneg (by exact_mod_cast hY)
  have hz : C≤(2+log (Y:ℝ))*loss p := by
    nlinarith only [hL,hC,ht,mul_nonneg ht (by linarith : 0≤loss p)]
  apply (abs_sub_le ((S p:ℝ)-retained p Y) (divisibleDiagonal p) _).trans
  have H := h hp ho Y hY hfit
  dsimp [cost] at H
  nlinarith only [H,hD p hp.pos,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg p (α:=ℝ))]

#print axioms diagonal
#print axioms original
end
end Arxiv.«2501.03234».ThetaContractedTriangleError
