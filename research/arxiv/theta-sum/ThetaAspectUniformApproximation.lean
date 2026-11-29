import ThetaAspectRationalRectangle
import ThetaRectangleScales

/-! A uniform approximation to the signed measure of every strict geometric cone. -/
namespace Arxiv.«2501.03234».ThetaAspectUniformApproximation
open Finset Real ThetaContractedThetaRows ThetaReciprocalCutoff ThetaHorizontalBlockMoment
open ThetaAspectRationalRectangle
noncomputable section

def residual (p Y J K : ℕ) := retained p Y/p-8/π^2*(rational p Y J K:ℝ)

theorem finite {p Y J K : ℕ} [Fact p.Prime] (hp : p%2=1) (hY : 0<Y) (hJ : J≤p/2)
    {B : ℝ} (hB : 0≤B) (bound : ∀ a b : ZMod p,b≠0 → ‖kloosterman a b‖≤B) :
    |residual p Y J K| ≤
      2*kernelDiscrepancy p B*(harmonic (p/2):ℝ)/(2*J+1) +
      4*(divisorMax p:ℝ)*(2*(harmonic (p/2):ℝ))^2/(2*K+1) +
      4*(J:ℝ)^2*(harmonic K:ℝ)/(p:ℝ)^2 := by
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have a := ThetaAspectDenominatorTail.bound (J:=J) hB bound hp hY hJ
  have b := ThetaAspectNumeratorTail.bound (K:=K) hY hJ
  have c := linear_error (K:=K) (Fact.out : p.Prime).pos hY hJ
  have ab := (abs_sub_le (retained p Y) (ThetaAspectDenominatorTail.strip p Y J)
    (ThetaAspectNumeratorTail.rectangle p Y J K)).trans (add_le_add a b)
  have abc := (abs_sub_le (retained p Y) (ThetaAspectNumeratorTail.rectangle p Y J K)
    ((8*p/π^2)*(rational p Y J K:ℝ))).trans (add_le_add ab c)
  rw [residual,show retained p Y/p-8/π^2*(rational p Y J K:ℝ) =
      (retained p Y-(8*p/π^2)*(rational p Y J K:ℝ))/p by field_simp,
    abs_div,abs_of_pos hp']
  apply (div_le_div_of_nonneg_right abc hp'.le).trans_eq
  field_simp

#print axioms finite
end
end Arxiv.«2501.03234».ThetaAspectUniformApproximation
