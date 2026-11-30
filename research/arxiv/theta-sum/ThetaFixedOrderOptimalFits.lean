import ThetaFixedOrderProjection
import ThetaRefittedDesign

/-! Even after fitting to the prime sample, fixed-order residue tables attain their exact Fourier error floor. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFixedOrderOptimalFits
open ThetaFixedOrderResidueTables (level model periodic)
open ThetaFixedOrderFourierLoss (floorRisk)
open ThetaFixedOrderProjection (component)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaLevelCoefficients (centered)
open ThetaRefittedUnitCells (mass bias variance)
open ThetaRefittedQuadraticRisk (loss)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

def risk (r h X : ℕ) (g : ℕ → ℕ → ℝ) := primeMean (fun p => (centered p-model r h g p)^2) X
def values (r h X : ℕ) : Set ℝ := {e | ∃ g,periodic r h g ∧ e=risk r h X g}
def fitted (r h X : ℕ) := sInf (values r h X)

lemma bounded (r h X : ℕ) : BddBelow (values r h X) := by
  refine ⟨0,?_⟩
  rintro _ ⟨g,_,rfl⟩
  exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

lemma nonempty (r h X : ℕ) : (values r h X).Nonempty :=
  ⟨risk r h X (component h),component h,ThetaFixedOrderProjection.component_period r h,rfl⟩

theorem uniform (r h : ℕ) (hAP : ProgressionMangoldt) {c : ℝ} (lt : c<floorRisk r h) :
    ∀ᶠ X : ℕ in atTop,∀ g,periodic r h g → c<risk r h X g := by
  let m := level h
  obtain ⟨a,w,b⟩ := ThetaRefittedUnitCells.limits m hAP
  have pos (u : ThetaRefittedUnitCells.UnitCell m) : 0< mass m u :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.lcmUpto_pos _)))
  filter_upwards [ThetaRefittedQuadraticRisk.uniform pos a w b lt] with X u
  intro g hg
  have per := ThetaFixedOrderResidueTables.on_mod hg
  obtain ⟨v,lo,lim⟩ := ThetaFixedOrderFourierLoss.table_risk hg hAP
  have eq := ThetaRefittedDesign.population m per lim hAP
  exact (u _ (lo.trans_eq eq.symm)).trans_le (ThetaRefittedDesign.sample_le m per X)

theorem fitted_limit (r h : ℕ) (hAP : ProgressionMangoldt) : Tendsto (fitted r h) atTop (𝓝 (floorRisk r h)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨d,cd,dh⟩ := exists_between hc
    filter_upwards [uniform r h hAP dh] with X hx
    apply cd.trans_le (le_csInf (nonempty r h X) ?_)
    rintro _ ⟨g,hg,rfl⟩
    exact (hx g hg).le
  · intro c hc
    filter_upwards [(ThetaFixedOrderProjection.attained r h hAP).eventually_lt_const hc] with X hx
    exact (csInf_le (bounded r h X) (show risk r h X (component h)∈values r h X from
      ⟨component h,ThetaFixedOrderProjection.component_period r h,rfl⟩)).trans_lt hx

end Arxiv.«2501.03234».ThetaFixedOrderOptimalFits
#print axioms Arxiv.«2501.03234».ThetaFixedOrderOptimalFits.fitted_limit
