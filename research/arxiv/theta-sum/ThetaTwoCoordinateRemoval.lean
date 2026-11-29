import ThetaMaskedRowCost
import ThetaInteriorSignObstruction

/-! Deleting two prescribed prime supports from the same signed sum. -/
namespace Arxiv.«2501.03234».ThetaTwoCoordinateRemoval
open Finset Real Filter ThetaCotangentTriangle ThetaReciprocalCutoff ThetaContractedThetaRows
open ThetaRemainingNegativeRows (inside outside)
open ThetaPrimeSupportEnvelope (envelope)
open ThetaSmallNumeratorMass (term term_eq)
open ThetaCoordinateRestriction (mass)
open ThetaNumeratorColumnAggregate (column)
open ThetaAspectColumns (first first_gt)
noncomputable section

theorem numerator {p Y : ℕ} [Fact p.Prime] (hp : p%2=1) (hY : 0<Y)
    {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime) {V : ℝ} (hV : 0≤V)
    (hc : ∀ k<p/2,|column p k (first Y k)|≤V) :
    |2*∑ k∈inside p Q,term p Y k| ≤ 2*(p:ℝ)*V*ThetaDivisorLogMean.mass (envelope Q p) := by
  have one (k : ℕ) (hk : k∈inside p Q) : |term p Y k|≤((p:ℝ)*V)*(1/(2*(k:ℝ)+1)) := by
    have hk' := mem_range.mp (mem_filter.mp hk).1
    have hw := (weight_pos (p:=p) (by omega : 0<2*k+1) (by omega)).le
    rw [term_eq hp hY,abs_mul,abs_of_nonneg hw]
    apply (mul_le_mul (weight_le (by omega) (by omega)) (hc k hk') (abs_nonneg _) (by positivity)).trans_eq
    push_cast;ring
  have hm := ThetaMaskedRowCost.envelope_sum p hQ (fun u => (u:ℝ)⁻¹) (fun _ => by positivity)
  have hm' : ∑ k∈inside p Q,1/(2*(k:ℝ)+1)≤ThetaDivisorLogMean.mass (envelope Q p) := by
    simpa only [ThetaDivisorLogMean.mass,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,one_div] using hm
  have hb := (abs_sum_le_sum_abs ..).trans (sum_le_sum one)
  rw [←mul_sum] at hb
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hm' (by positivity))) (by norm_num)).trans_eq (by ring)

theorem finite {p Y : ℕ} [Fact p.Prime] (hp : p%2=1) (hY : 0<Y)
    {P Q : Finset ℕ} (hP : ∀ q∈P,q.Prime) (hQ : ∀ q∈Q,q.Prime) {V : ℝ} (hV : 0≤V)
    (hc : ∀ k<p/2,|column p k (first Y k)|≤V) :
    |retained p Y-mass p Y (outside p P) (outside p Q)| ≤
    2*(p:ℝ)*V*ThetaDivisorLogMean.mass (envelope Q p)+2*(p:ℝ)*ThetaDivisorLogMean.logMass (envelope P p) := by
  apply (abs_sub_le (retained p Y) (mass p Y (range (p/2)) (outside p Q)) _).trans
  rw [ThetaCoordinateRestriction.remove_columns hY,ThetaCoordinateRestriction.remove_rows]
  exact add_le_add (numerator hp hY hQ hV hc) (ThetaMaskedRowCost.aggregate hY _ hP)

#print axioms numerator
#print axioms finite
end
end Arxiv.«2501.03234».ThetaTwoCoordinateRemoval
