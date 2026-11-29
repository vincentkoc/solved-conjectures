import ThetaHardySignedTailGeometry
import ThetaHardyMassMesh
import ThetaHardyRowPrediction

/-! Summing the rowwise Farey error costs at most six times the square of the primitive cutoff. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardySignedTailApproximation
open ThetaHardyExtremeCutoff ThetaPrimitiveHardyInjection ThetaExtremeHardyLabels ThetaHardyRowPrediction
open ThetaHardyWedgeCounts ThetaHardyFullCharge ThetaHardyFareyEstimate ThetaHardyChargeMesh

def signedRows (p : ℕ) (A : Finset ℕ) := ∑ h∈A,(S' h p:ℝ)

theorem individual_error {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hHp : H<p)
    {u b : ℕ} (hz : (u,b)∈labels H) :
    |(S' (rowIndex p (u,b)) p:ℝ)-(p:ℝ)*(((u:ℝ)*b)⁻¹*polarity p (u,b))|≤2*((u:ℝ)+b)+2 := by
  obtain ⟨hu,hb,ou,ob,hc,_⟩ := spec.mp hz
  have e := individual hp hu.1 hb.1 hc (unit p u) (unit p b)
    (unit_coe hu.1 (hu.2.trans_lt hHp)) (unit_coe hb.1 (hb.2.trans_lt hHp))
  rw [if_pos ⟨ou,ob⟩,Nat.cast_mul] at e
  rw [source_value hp,Int.cast_mul,ThetaHardySignedTailCounts.signed hp hHp hz]
  change |polarity p (u,b)*(ThetaRationalRows.row (slope p u b):ℝ)-_|≤_
  rw [show polarity p (u,b)*(ThetaRationalRows.row (slope p u b):ℝ)-
    (p:ℝ)*(((u:ℝ)*b)⁻¹*polarity p (u,b))=polarity p (u,b)*
    ((ThetaRationalRows.row (slope p u b):ℝ)-(p:ℝ)/((u:ℝ)*b)) by ring,abs_mul]
  exact (mul_le_mul_of_nonneg_right (polarity_small p (u,b)) (abs_nonneg _)).trans (by simpa only [one_mul,ThetaExtremeHardyLabels.slope] using e)

theorem original {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hHp : H<p) (small : 2*H^2<p) :
    |signedRows p (predicted p H)-(p:ℝ)*massCharge p H|≤6*(H:ℝ)^2 := by
  classical
  rw [signedRows,predicted_prime,sum_image (fun _ ha _ hb eq => injective_of_small hHp small ha hb eq),
    massCharge,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ z∈labels H,((2*(z.1+z.2)+2:ℕ):ℝ) := sum_le_sum fun ⟨u,b⟩ hz => by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using individual_error hp hHp hz
    _ ≤ _ := by exact_mod_cast ThetaHardySignedTailGeometry.cost H

end Arxiv.«2501.03234».ThetaHardySignedTailApproximation
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailApproximation.original
