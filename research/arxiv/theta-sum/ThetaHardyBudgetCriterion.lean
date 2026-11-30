import ThetaHardyDivergingBudget
import ThetaHardyBudgetMeanSquare
import ThetaHardyBoundedRowObstruction

/-! Exact prime-density row-budget criterion for mean-square recovery of the canonical theta residual. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBudgetCriterion
open ThetaHardyBudgetCounts (height size correction)
open ThetaHardyBudgetSelection (actual rows)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaSignedRowRemainder (evenRows)
open ThetaHardyPrimeDensityFilter (ordinary zeroDensity)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaHardyEndpointDenominators (endpoint)
open ThetaHardyHyperbolicEndpoint (cutoff)

def discrepancy (A : ℕ → Finset ℕ) (p : ℕ) :=
  (S p:ℝ)/p-log (p:ℝ)/2-(correction (A p).card+signedRows p (A p)/p)

theorem original (hAP : ProgressionMangoldt) (B : ℕ → ℕ) :
    Tendsto B ordinary atTop ↔ ∃ A : ℕ → Finset ℕ,
      (∀ p,A p⊆evenRows p ∧ (A p).card≤B p) ∧
      Tendsto (primeMean (fun p => (discrepancy A p)^2)) atTop (𝓝 0) := by
  constructor
  · intro grow
    obtain ⟨s,_,accurate⟩ := ThetaHardyDivergingBudget.schedule hAP grow
    exact ⟨fun p => rows B (s p) p,fun p => ThetaHardyBudgetSelection.budget B (s p) p,accurate⟩
  · rintro ⟨A,room,accurate⟩
    have need := ThetaHardyBoundedRowObstruction.count_centering hAP A correction (fun p _ => (room p).1)
      (ThetaHardyBudgetMeanSquare.density accurate)
    exact tendsto_atTop.mpr (fun J => (need.eventually_ge_atTop J).mono (fun p le => le.trans (room p).2))

lemma inhabited : NeBot ordinary := by
  apply Filter.neBot_iff.mpr
  intro bot
  have bad : ∀ᶠ p : ℕ in ordinary,False := by simp [bot]
  change zeroDensity (fun _ => ¬False) at bad
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  obtain ⟨X,H,C⟩ := ((bad.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).and (grow.eventually_gt_atTop 0)).exists
  change (0:ℝ)<X.primeCounting at C
  simp [ThetaPrimeDensity.primeSet,Nat.primesLE_card_eq_primeCounting,C.ne'] at H
  linarith

theorem positive (hAP : ProgressionMangoldt) (j : ℕ) : 0<‖cutoff (height j)-endpoint‖^2 := by
  let : NeBot ordinary := inhabited
  by_contra! h
  have z := le_antisymm h (sq_nonneg _)
  have lim := ThetaHardyClippedBudgetRisk.original hAP ThetaHardyPrimeDensityFilter.top j
  rw [z] at lim
  let A (p : ℕ) := rows id j p
  have need := ThetaHardyBoundedRowObstruction.count_centering hAP A correction
    (fun p _ => (ThetaHardyBudgetSelection.budget id j p).1) (ThetaHardyBudgetMeanSquare.density lim)
  obtain ⟨p,large⟩ := (need.eventually_gt_atTop (size j)).exists
  change size j < (rows id j p).card at large
  unfold rows at large
  split_ifs at large with good
  · exact (ne_of_gt large) good.1
  · simp at large

theorem bound : ∃ D : ℝ,0<D ∧ ∀ j : ℕ,‖cutoff (height j)-endpoint‖^2≤D*(height j:ℝ)^(-(2/33:ℝ)) := by
  obtain ⟨D,d,H⟩ := ThetaHardyEndpointPowerSaving.power_saving
  refine ⟨D^2,sq_pos_of_pos d,?_⟩
  intro j
  have pos : 0<height j := Nat.succ_pos _
  have h := pow_le_pow_left₀ (norm_nonneg _) (H _ pos) 2
  rw [mul_pow] at h
  have eq : ((height j:ℝ)^(-ThetaHardyEndpointPowerSaving.saving))^2=(height j:ℝ)^(-(2/33:ℝ)) := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg (height j))]
    norm_num [ThetaHardyEndpointPowerSaving.saving]
  rwa [eq] at h

end Arxiv.«2501.03234».ThetaHardyBudgetCriterion
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetCriterion.original
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetCriterion.positive
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetCriterion.bound
