import ThetaHardySparseSeparation
import ThetaHardySparseOffDiagonal
import ThetaHardyPowerHeightAxis
import ThetaPrimeResidualLaw

/-! The centered sum of the original rows outside a double-logarithmic extreme set. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySparseReconstruction
open ThetaHardyDoubleLogCutoff (height)
open ThetaHardyExtremeCutoff (extreme)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaHardyFullCharge (massCharge)
open ThetaHardySignedTailMesh (axisWeight)
open ThetaHardyLabelMoment (weighted)
open ThetaHardySparseLowRows (scale)
open ThetaHardySparseEnergy (energy)
open ThetaNaturalPrimeMeans (primeMean prime_mean_of_convergence)
open ThetaPrimeTailTransfer (scaledOff)
open ThetaCharacterPrimeMeans (residual)
open ThetaDiagonalConstant ThetaDivisibleDiagonal

def subtotal (p : ℕ) := signedRows p (extreme p (height p))
def offset : ℝ := diagonalConstant-(eulerMascheroniConstant+log 2)/2
def error (p : ℕ) := residual p-(subtotal p/(p:ℝ)-log (height p:ℝ)/2)-offset
def reciprocal (p : ℕ) := scale*scaledOff p-weighted (height p) (height p) p

lemma remainder {ε : ℝ} (he : 0<ε) : ∀ᶠ p : ℕ in atTop,p.Prime → |error p-reciprocal p|<ε := by
  let η := ε/4
  have pos : 0<η := by dsimp [η];positivity
  have axis := ThetaHardyPowerHeightAxis.centered.comp ThetaHardyDoubleLogCutoff.grows
  have cost := (ThetaHardySparseSeparation.powers 2).const_mul 6
  rw [mul_zero] at cost
  filter_upwards [Metric.tendsto_nhds.mp diagonal_second_order η pos,Metric.tendsto_nhds.mp axis η pos,
    cost.eventually_lt_const pos,ThetaHardySparseSeparation.approximation,eventually_gt_atTop 2] with p d a c h big pr
  let : Fact p.Prime := ⟨pr⟩
  let H := height p
  let D := divisibleDiagonal p/p-log (p:ℝ)/2-diagonalConstant
  let A := axisWeight H-log (H:ℝ)/2-(eulerMascheroniConstant+log 2)/2
  let U := subtotal p/(p:ℝ)-massCharge p H
  change |D|<η at d
  change |A|<η at a
  have u : |U|<η := (h pr).trans_lt (by simpa only [mul_div_assoc] using c)
  have full : residual p-(diagonalConstant+scale*scaledOff p)=D := by
    simp only [ThetaCharacterPrimeMeans.residual,ThetaHardySparseLowRows.scale,scaledOff,
      S_eq_diagonal_add_offDiagonal (pr.eq_two_or_odd.resolve_left (by omega)),add_div,D]
    field_simp [pi_ne_zero]
    ring
  have eq : massCharge p H=axisWeight H+weighted H H p := ThetaHardyFullCharge.mass_eq p H
  have exactError : error p-reciprocal p=D-A-U := by
    dsimp only [error,reciprocal,offset,A,U]
    change residual p-(subtotal p/(p:ℝ)-log (H:ℝ)/2)-_-(scale*scaledOff p-weighted H H p)=_
    linarith only [eq,full]
  rw [exactError,abs_lt]
  have ⟨d1,d2⟩ := abs_lt.mp d
  have ⟨a1,a2⟩ := abs_lt.mp a
  have ⟨u1,u2⟩ := abs_lt.mp u
  dsimp [η] at *
  constructor <;> linarith only [d1,d2,a1,a2,u1,u2,he]

theorem original : Tendsto (primeMean (fun p => (error p)^2)) atTop (𝓝 0) := by
  let r (p : ℕ) := error p-reciprocal p
  have head : Tendsto (energy r) atTop (𝓝 0) := by
    apply prime_mean_of_convergence
    intro ε he
    filter_upwards [remainder (sqrt_pos.mpr he)] with p b pr
    have h := abs_lt.mp (b pr)
    rw [sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact (sq_lt_sq' h.1 h.2).trans_eq (sq_sqrt he.le)
  have tail := ThetaHardySparseOffDiagonal.original
  have bound := (head.add tail).const_mul 2
  simp only [add_zero,mul_zero] at bound
  apply squeeze_zero (fun X => ThetaHardySparseEnergy.nonneg error X) _ bound
  intro X
  have pwise (p : ℕ) : (error p)^2≤2*((r p)^2+(reciprocal p)^2) := by
    have z : error p=r p+reciprocal p := by unfold r;ring
    nlinarith only [sq_nonneg (r p-reciprocal p),congrArg (fun x : ℝ => x^2) z]
  have m := ThetaPrimeLaw.mean_mono pwise X
  rwa [ThetaHardySparseEnergy.mul_mean,ThetaPrimeLaw.mean_add] at m

end Arxiv.«2501.03234».ThetaHardySparseReconstruction
#print axioms Arxiv.«2501.03234».ThetaHardySparseReconstruction.original
