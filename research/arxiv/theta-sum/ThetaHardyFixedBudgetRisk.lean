import ThetaHardyFixedBudgetModel
import ThetaHardyEndpointPrimeSquares
import ThetaHardyEndpointPowerSaving

/-! Exact limiting squared error of a fixed original extreme-row cutoff. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyFixedBudgetRisk
open ThetaHardyFixedBudgetModel (centered error)
open ThetaHardyLabelMoment (weighted)
open ThetaCharacterPrimeMeans (residual)
open ThetaDiagonalConstant (diagonalConstant)
open ThetaHardyEndpointDenominators (endpoint)
open ThetaHardyHyperbolicEndpoint (cutoff)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaPrimeLaw

lemma bounded {h : ℕ} (pos : 0<h) : ∃ M : ℝ,0≤M ∧ ∀ p,p.Prime → |centered h p|≤M := by
  obtain ⟨N,q⟩ := eventually_atTop.mp (ThetaHardyFixedBudgetModel.close pos (by norm_num : (0:ℝ)<1))
  let A := ∑ p∈range N,|centered h p|
  let B := ∑ a∈range h.factorial,|weighted h h a|
  have a : 0≤A := sum_nonneg (fun _ _ => abs_nonneg _)
  have b : 0≤B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨A+B+1,by linarith,?_⟩
  intro p pr
  by_cases small : p<N
  · have u : |centered h p|≤A := single_le_sum (f:=fun p => |centered h p|) (fun _ _ => abs_nonneg _) (mem_range.mpr small)
    linarith
  · have z : |weighted h h (p%h.factorial)|≤B := single_le_sum (f:=fun a => |weighted h h a|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.mod_lt _ (Nat.factorial_pos _)))
    rw [ThetaHardyFixedBudgetModel.periodic h p] at z
    have v := abs_sub_le (centered h p) (weighted h h p) 0
    simp only [sub_zero] at v
    linarith only [a,z,v,q p (le_of_not_gt small) pr]

lemma fourth (hAP : ProgressionMangoldt) {f : ℕ → ℝ} {L : ℝ} (_pos : 0≤L)
    (bound : ∀ p,p.Prime → |f p|≤|residual p|+L) :
    ∃ D : ℝ,0<D ∧ ∀ᶠ X : ℕ in atTop,primeMean (fun p => f p^4) X≤D := by
  let test (x : ℝ) := (|x|+L)^4
  have growth (x : ℝ) : |test x|≤(1+|-L|)^4*(1+|x|^4) := by
    simpa only [test,sub_neg_eq_add,abs_abs] using ThetaResidualMoments.centered_growth (-L) 4 |x|
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  have lim := (ThetaResidualMoments.prime_polynomial_growth hAP hF (φ:=test) (by dsimp [test];fun_prop) growth).2
  let z := ∫ x,test x ∂(haarLaw F:Measure ℝ)
  refine ⟨|z|+1,by positivity,?_⟩
  filter_upwards [lim.eventually_lt_const (by linarith only [le_abs_self z] : z < |z|+1)] with X hx
  apply (ThetaHardyEndpointFourth.prime_mono (f:=fun p => f p^4) (g:=fun p => test (residual p)) _ X).trans hx.le
  intro p pr
  simpa only [test,Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ (abs_nonneg _) (bound p pr) 4

theorem original (hAP : ProgressionMangoldt) {h : ℕ} (pos : 0<h) :
    Tendsto (primeMean (fun p => (error h p)^2)) atTop (𝓝 (‖cutoff h-endpoint‖^2)) := by
  obtain ⟨M,m,row⟩ := bounded pos
  obtain ⟨_,_,b⟩ := fourth hAP (L:=|diagonalConstant|+M) (by positivity) (f:=error h) (fun p hp => by
    have u := abs_sub (residual p-diagonalConstant) (centered h p)
    have v := abs_sub (residual p) diagonalConstant
    change |residual p-diagonalConstant-centered h p|≤_
    linarith only [u,v,row p hp])
  rw [norm_sub_rev]
  exact ThetaHardyEndpointPrimeSquares.test hAP (ThetaHardyFixedBudgetModel.difference pos) b

end Arxiv.«2501.03234».ThetaHardyFixedBudgetRisk
#print axioms Arxiv.«2501.03234».ThetaHardyFixedBudgetRisk.original
