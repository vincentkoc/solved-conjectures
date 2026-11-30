import ThetaHardyBudgetCounts
import ThetaHardyFixedBudgetModel
import ThetaHardyPrimeDensityFilter
import ThetaPrimeResidualLaw

/-! Selection of a fixed odd hyperbola within a pointwise row budget, with its exact count-based correction. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyBudgetSelection
open ThetaHardyBudgetCounts (height size correction)
open ThetaHardyExtremeCutoff (extreme)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaHardyFixedBudgetModel (centered error)
open ThetaHardySignedTailMesh (axisWeight)
open ThetaCharacterPrimeMeans (residual)
open ThetaSignedRowRemainder (evenRows)
open ThetaDiagonalConstant (diagonalConstant)
open ThetaHardyPrimeDensityFilter (ordinary zeroDensity)

def fits (B : ℕ → ℕ) (j p : ℕ) := (extreme p (height j)).card=size j ∧ size j≤B p
instance (B : ℕ → ℕ) (j p : ℕ) : Decidable (fits B j p) := by unfold fits;infer_instance

def rows (B : ℕ → ℕ) (j p : ℕ) := if fits B j p then extreme p (height j) else ∅

def actual (B : ℕ → ℕ) (j p : ℕ) :=
  residual p-(correction (rows B j p).card+signedRows p (rows B j p)/(p:ℝ))

theorem budget (B : ℕ → ℕ) (j p : ℕ) : rows B j p⊆evenRows p ∧ (rows B j p).card≤B p := by
  unfold rows
  split_ifs with h
  · exact ⟨filter_subset ..,h.1.trans_le h.2⟩
  · simp

theorem selected {B : ℕ → ℕ} (grow : Tendsto B ordinary atTop) (j : ℕ) : ∀ᶠ p in ordinary,fits B j p := by
  have hj : 0<height j := Nat.succ_pos _
  filter_upwards [grow.eventually_ge_atTop (size j),ThetaHardyPrimeDensityFilter.odd,
    ThetaHardyPrimeDensityFilter.top.eventually (ThetaHardyFixedBudgetModel.fit hj)] with p room ⟨pr,odd⟩ ⟨ok,lt,cap⟩
  let : Fact p.Prime := ⟨pr⟩
  exact ⟨ThetaHardyBudgetCounts.cardinal odd ok lt cap,room⟩

lemma equal {B : ℕ → ℕ} {j p : ℕ} (ok : fits B j p) : actual B j p=error (height j) p := by
  simp only [actual,rows,if_pos ok,ok.1,ThetaHardyBudgetCounts.decodes,error,centered,ThetaHardyEndpointIdentification.original]
  ring

lemma skipped {B : ℕ → ℕ} {j p : ℕ} (no : ¬fits B j p) : actual B j p=residual p := by
  simp [actual,rows,no,signedRows,correction]

end Arxiv.«2501.03234».ThetaHardyBudgetSelection
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetSelection.budget
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetSelection.selected
