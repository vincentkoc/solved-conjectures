import ThetaRefittedDesign
import ThetaHardyOptimalResidues

/-! Ordinary empirical least-squares risk for the canonical centered theta sum and its additive residue predictors. -/
noncomputable section
open Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaRefittedResidueRisk
open ThetaHardyAdditivePeriods (bank periodic)
open ThetaHardyConductorProjection (omitted)
open ThetaHardyAdditiveRisk (component)
open ThetaLevelCoefficients (centered)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaRefittedUnitCells (base weight moment mass bias variance)
open ThetaRefittedDesign (vector)
open ThetaRefittedQuadraticRisk (loss)
local instance (h : ℕ) : NeZero h.factorial := ⟨(Nat.factorial_pos _).ne'⟩

def risk (h X : ℕ) (g : ℕ → ℕ → ℝ) := primeMean (fun p => (centered p-bank h g p)^2) X
def values (h X : ℕ) : Set ℝ := {r | ∃ g,periodic h g ∧ r=risk h X g}
def fitted (h X : ℕ) := sInf (values h X)

lemma bounded (h X : ℕ) : BddBelow (values h X) := by
  refine ⟨0,?_⟩
  rintro _ ⟨g,_,rfl⟩
  unfold risk primeMean
  exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

lemma nonempty (h X : ℕ) : (values h X).Nonempty :=
  ⟨risk h X (component h),component h,ThetaHardyAdditiveRisk.component_period h,rfl⟩

theorem uniform (h : ℕ) (hAP : ProgressionMangoldt) {c : ℝ} (lt : c<omitted h) :
    ∀ᶠ X : ℕ in atTop,∀ g,periodic h g → c<risk h X g := by
  let m := h.factorial
  obtain ⟨a,w,b⟩ := ThetaRefittedUnitCells.limits m hAP
  have pos (u : ThetaRefittedUnitCells.UnitCell m) : 0< mass m u := by
    unfold mass
    exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.factorial_pos _)))
  have U := ThetaRefittedQuadraticRisk.uniform pos a w b lt
  filter_upwards [U] with X u
  intro g hg
  have per := ThetaHardyAdditivePeriods.on_mod hg
  have exact := ThetaRefittedDesign.population m per (ThetaHardyAdditiveRisk.exact_risk hg hAP) hAP
  have lower : omitted h≤loss variance (mass m) (bias m) (vector m (bank h g)) := by
    rw [exact]
    exact ThetaHardyOptimalResidues.dominates
  exact (u _ lower).trans_le (ThetaRefittedDesign.sample_le m per X)

theorem original (h : ℕ) (hAP : ProgressionMangoldt) :
    Tendsto (fitted h) atTop (𝓝 (omitted h)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨d,cd,dh⟩ := exists_between hc
    filter_upwards [uniform h hAP dh] with X hx
    apply cd.trans_le (le_csInf (nonempty h X) ?_)
    rintro _ ⟨g,hg,rfl⟩
    exact (hx g hg).le
  · intro c hc
    filter_upwards [(ThetaHardyOptimalResidues.attained h hAP).eventually_lt_const hc] with X hx
    exact (csInf_le (bounded h X) (show risk h X (component h)∈values h X from
      ⟨component h,ThetaHardyAdditiveRisk.component_period h,rfl⟩)).trans_lt hx

end Arxiv.«2501.03234».ThetaRefittedResidueRisk
#print axioms Arxiv.«2501.03234».ThetaRefittedResidueRisk.uniform
#print axioms Arxiv.«2501.03234».ThetaRefittedResidueRisk.original
