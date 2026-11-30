import ThetaPairwiseCapturedConductors
import ThetaPairwiseProjection
import ThetaPairwiseRiskScale
import ThetaRefittedDesign
import ThetaOptimalPeriodPrediction

/-! Even after fitting to the prime sample, pairwise residue tables attain the lcm error scale. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaPairwiseOptimalFits
open ThetaPairwiseResidueTables (level model periodic)
open ThetaPairwiseFourierLoss (floorRisk)
open ThetaPairwiseProjection (component)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaLevelCoefficients (centered)
open ThetaRefittedUnitCells (mass bias variance)
open ThetaRefittedQuadraticRisk (loss)
open ThetaPrimeDivisibleMass (constantSum)
open ThetaLCMPredictionLimit (scale)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

def risk (h X : ℕ) (g : (ℕ × ℕ) → ℕ → ℝ) := primeMean (fun p => (centered p-model h g p)^2) X
def values (h X : ℕ) : Set ℝ := {r | ∃ g,periodic h g ∧ r=risk h X g}
def fitted (h X : ℕ) := sInf (values h X)

lemma bounded (h X : ℕ) : BddBelow (values h X) := by
  refine ⟨0,?_⟩
  rintro _ ⟨g,_,rfl⟩
  exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

lemma nonempty (h X : ℕ) : (values h X).Nonempty :=
  ⟨risk h X (component h),component h,ThetaPairwiseProjection.periods h,rfl⟩

theorem uniform (h : ℕ) (hAP : ProgressionMangoldt) {c : ℝ} (lt : c<floorRisk h) :
    ∀ᶠ X : ℕ in atTop,∀ g,periodic h g → c<risk h X g := by
  let m := level h
  obtain ⟨a,w,b⟩ := ThetaRefittedUnitCells.limits m hAP
  have pos (u : ThetaRefittedUnitCells.UnitCell m) : 0< mass m u :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.lcmUpto_pos _)))
  filter_upwards [ThetaRefittedQuadraticRisk.uniform pos a w b lt] with X u
  intro g hg
  have per := ThetaPairwiseResidueTables.on_mod hg
  obtain ⟨v,lo,lim⟩ := ThetaPairwiseFourierLoss.table_risk hg hAP
  have eq := ThetaRefittedDesign.population m per lim hAP
  exact (u _ (lo.trans_eq eq.symm)).trans_le (ThetaRefittedDesign.sample_le m per X)

theorem fitted_limit (h : ℕ) (hAP : ProgressionMangoldt) : Tendsto (fitted h) atTop (𝓝 (floorRisk h)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨d,cd,dh⟩ := exists_between hc
    filter_upwards [uniform h hAP dh] with X hx
    apply cd.trans_le (le_csInf (nonempty h X) ?_)
    rintro _ ⟨g,hg,rfl⟩
    exact (hx g hg).le
  · intro c hc
    filter_upwards [(ThetaPairwiseProjection.attained h hAP).eventually_lt_const hc] with X hx
    exact (csInf_le (bounded h X) (show risk h X (component h)∈values h X from
      ⟨component h,ThetaPairwiseProjection.periods h,rfl⟩)).trans_lt hx

theorem original (hAP : ProgressionMangoldt) :
    Tendsto (fun h : ℕ => scale h*floorRisk h) atTop (𝓝 constantSum) := by
  have base := ThetaLCMPredictionLimit.original hAP
  have hi := base.add (ThetaPairwiseRiskScale.negligible hAP)
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' base hi
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with h hh
    exact mul_le_mul_of_nonneg_left (ThetaPairwiseCapturedConductors.sandwich (by omega : 0<h) hAP).1 (ThetaLCMPredictionLimit.scale_pos hh).le
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with h hh
    have B := mul_le_mul_of_nonneg_left (ThetaPairwiseCapturedConductors.sandwich (by omega : 0<h) hAP).2 (ThetaLCMPredictionLimit.scale_pos hh).le
    simpa only [mul_add] using B

end Arxiv.«2501.03234».ThetaPairwiseOptimalFits
#print axioms Arxiv.«2501.03234».ThetaPairwiseOptimalFits.fitted_limit
#print axioms Arxiv.«2501.03234».ThetaPairwiseOptimalFits.original
