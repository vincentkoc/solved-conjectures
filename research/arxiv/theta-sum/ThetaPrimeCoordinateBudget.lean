import ThetaTwoCoordinateRemoval
import ThetaTwoOrderScales
import ThetaOrderSupport

/-! Uniform cost of deleting two prescribed prime supports from every separated cone. -/
namespace Arxiv.«2501.03234».ThetaPrimeCoordinateBudget
open Finset Filter Real ThetaPrimeSupportEnvelope ThetaBoundedOrderPrimes ThetaTwoOrderScales
open ThetaUniformNumeratorColumns ThetaNumeratorHeightScale ThetaBourgainGaraev
open ThetaContractedThetaRows (retained)
open ThetaRemainingNegativeRows (outside)
open ThetaCoordinateRestriction (mass)
noncomputable section

theorem uniform (estimate : InitialSumEstimate) : ∃ c : ℝ,0<c ∧ ∀ᶠ p : ℕ in atTop,
    p.Prime → _root_.Odd p → ∀ Y : ℕ,0<Y → ∀ P Q : Finset ℕ,
    (∀ q∈P,q.Prime) → (∀ q∈Q,q.Prime) →
    (P.card:ℝ)≤ThetaPrimeSupportScale.capacity p →
    (Q.card:ℝ)*log (p:ℝ)≤(colBudget c p:ℝ) →
    |retained p Y-mass p Y (outside p P) (outside p Q)|≤(p:ℝ)*log p/16 := by
  obtain ⟨A,hA,hcol⟩ := ThetaUniformNumeratorColumns.original estimate
  let c := 1/(4096*A)
  have hc : 0<c := by dsimp [c];positivity
  have he : A*c=1/4096 := by dsimp [c];field_simp
  refine ⟨c,hc,?_⟩
  filter_upwards [hcol,ThetaPrimeSupportScale.bounds,ThetaTwoOrderScales.col hc,
    ThetaNumeratorHeightScale.positive] with p hV hrow hcol hz
  intro hp ho Y hY P Q hP hQ hPc hQc
  letI : Fact p.Prime := ⟨hp⟩
  have hv : 0≤A*cost p := mul_nonneg hA.le hz.1.le
  have hl : 0≤log (p:ℝ) := log_nonneg (by exact_mod_cast hp.one_le)
  have H := ThetaTwoCoordinateRemoval.finite (Nat.odd_iff.mp ho) hY hP hQ hv
    (fun k hk => hV (Nat.odd_iff.mp ho) k hk _ (Nat.zero_lt_of_lt (ThetaAspectColumns.first_gt hY k)))
  have hq := (ThetaDivisorBudget.bounds (positive hQ p) hcol.1 ((log_bound hQ hp.pos).trans hQc) hcol.2.1).1
  have hr := (ThetaDivisorBudget.bounds (positive hP p) hrow.1
    ((log_bound hP hp.pos).trans ((mul_le_mul_of_nonneg_right hPc hl).trans hrow.2.2.1)) hrow.2.1).2
  have hq' := (mul_le_mul_of_nonneg_left (hq.trans hcol.2.2.2) hv)
  have hm : A*cost p*(66*(c*reach p))=66/4096*log (p:ℝ) := by
    calc _ = 66*(A*c)*(reach p*cost p) := by ring
         _ = _ := by rw [he,hz.2.2];ring
  rw [hm] at hq'
  have hr' : 2*ThetaDivisorLogMean.logMass (envelope P p)≤log (p:ℝ)/512 := by
    linarith only [hr,hrow.2.2.2]
  apply H.trans
  nlinarith only [mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg p (α:=ℝ)),
    mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg p (α:=ℝ)),mul_nonneg (Nat.cast_nonneg p (α:=ℝ)) hl]

#print axioms uniform
end
end Arxiv.«2501.03234».ThetaPrimeCoordinateBudget
