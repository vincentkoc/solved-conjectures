import ThetaHardyFixedBudgetRisk
import ThetaHardyBudgetSelection

/-! Clipping a fixed hyperbola to any diverging row budget preserves its exact limiting squared error. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyClippedBudgetRisk
open ThetaHardyBudgetCounts (height)
open ThetaHardyBudgetSelection (actual fits)
open ThetaHardyFixedBudgetModel (error centered)
open ThetaHardyPrimeDensityFilter (ordinary zeroDensity)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaPrimeDensity (primeSet)
open ThetaHardyEndpointDenominators (endpoint)
open ThetaHardyHyperbolicEndpoint (cutoff)
open ThetaHardyEndpointIdentification (asL1)
open ThetaCharacterPrimeMeans (residual)
open ThetaDiagonalConstant (diagonalConstant)
open ThetaPrimeLaw

lemma compare {B : ℕ → ℕ} (grow : Tendsto B ordinary atTop) (j : ℕ) :
    Tendsto (primeMean (fun p => |actual B j p-error (height j) p|)) atTop (𝓝 0) := by
  classical
  obtain ⟨M,m,bd⟩ := ThetaHardyFixedBudgetRisk.bounded (h:=height j) (Nat.succ_pos _)
  let L := |diagonalConstant|+M
  have pos : 0≤L := by dsimp [L];positivity
  have rare : zeroDensity (fun p => ¬fits B j p) := ThetaHardyBudgetSelection.selected grow j
  have tail := rare.const_mul L
  rw [mul_zero] at tail
  apply squeeze_zero (fun _ => div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (Nat.cast_nonneg _)) _ tail
  intro X
  have v := ThetaHardyEndpointFourth.prime_mono (f:=fun p => |actual B j p-error (height j) p|)
    (g:=fun p => if ¬fits B j p then L else 0) (fun p pr => by
      by_cases h : fits B j p
      · simp only [h,not_true_eq_false,if_false,ThetaHardyBudgetSelection.equal h,sub_self,abs_zero,le_refl]
      · simp only [if_pos h,ThetaHardyBudgetSelection.skipped h,error,ThetaHardyEndpointIdentification.original]
        rw [show residual p-(residual p-diagonalConstant-centered (height j) p)=diagonalConstant+centered (height j) p by ring]
        exact (abs_add_le ..).trans (by dsimp [L];linarith only [bd p pr])) X
  apply v.trans_eq
  have same : ((Nat.primesLE X).filter fun p => ¬fits B j p)=primeSet (fun p => ¬fits B j p) X := by
    ext p;simp [primeSet]
  simp only [primeMean,←sum_filter,sum_const,nsmul_eq_mul,same]
  ring

theorem represents {B : ℕ → ℕ} (grow : Tendsto B ordinary atTop) (j : ℕ) :
    Represents (actual B j) (asL1 (endpoint-cutoff (height j))) := by
  intro ε he
  obtain ⟨T,g,per,p,H⟩ := ThetaHardyFixedBudgetModel.difference (h:=height j) (Nat.succ_pos _) (ε/2) (half_pos he)
  refine ⟨T,g,per,?_,H.trans (half_le_self he.le)⟩
  filter_upwards [p,(compare grow j).eventually_le_const (half_pos he)] with X v w
  have m := mean_mono (fun n => abs_sub_le (actual B j n) (error (height j) n) (g n)) X
  rw [mean_add] at m
  linarith

theorem original (hAP : ProgressionMangoldt) {B : ℕ → ℕ} (grow : Tendsto B ordinary atTop) (j : ℕ) :
    Tendsto (primeMean (fun p => (actual B j p)^2)) atTop (𝓝 (‖cutoff (height j)-endpoint‖^2)) := by
  obtain ⟨M,m,bd⟩ := ThetaHardyFixedBudgetRisk.bounded (h:=height j) (Nat.succ_pos _)
  let L := |diagonalConstant|+M
  have pos : 0≤L := by dsimp [L];positivity
  obtain ⟨_,_,H⟩ := ThetaHardyFixedBudgetRisk.fourth hAP (f:=actual B j) pos (fun p pr => by
    by_cases h : fits B j p
    · rw [ThetaHardyBudgetSelection.equal h]
      change |residual p-diagonalConstant-centered (height j) p|≤|residual p|+(|diagonalConstant|+M)
      linarith only [abs_sub (residual p-diagonalConstant) (centered (height j) p),abs_sub (residual p) diagonalConstant,bd p pr]
    · rw [ThetaHardyBudgetSelection.skipped h]
      linarith)
  rw [norm_sub_rev]
  exact ThetaHardyEndpointPrimeSquares.test hAP (represents grow j) H

end Arxiv.«2501.03234».ThetaHardyClippedBudgetRisk
#print axioms Arxiv.«2501.03234».ThetaHardyClippedBudgetRisk.original
