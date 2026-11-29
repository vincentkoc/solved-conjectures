import ThetaShiftedEulerSeries
import ThetaConductorFactorProduct
import ThetaFiniteGeometricError

/-! Uniform polynomial approximation to the rational product on a fixed finite prime set. -/
namespace Arxiv.«2501.03234».ThetaFinitePhaseApproximation
open Finset Filter ThetaShiftedEulerSeries ThetaConductorFactorProduct
noncomputable section

def radius (t : OddPrime) := ∑' n,|coeff (t.val:ℝ) n|
theorem gt_one (t : OddPrime) : 1<(t.val:ℝ) := by exact_mod_cast t.property.1.one_lt
theorem radius_nonneg (t : OddPrime) : 0≤radius t := tsum_nonneg (fun _ => abs_nonneg _)

theorem trunc_bound (t : OddPrime) {z : ℂ} (hz : ‖z‖=1) (B : ℕ) : ‖trunc t.val z B‖≤radius t := by
  apply (norm_sum_le ..).trans
  simp_rw [point_norm hz]
  exact (summable (gt_one t)).sum_le_tsum _ (fun _ _ => abs_nonneg _)

theorem shifted_bound (t : OddPrime) {z : ℂ} (hz : ‖z‖=1) : ‖z*localValue t.val z‖≤radius t := by
  rw [←series (gt_one t) hz]
  have h : Summable (fun n => ‖term (t.val:ℝ) z n‖) := by simpa only [point_norm hz] using summable (gt_one t)
  simpa only [point_norm hz,radius] using norm_tsum_le_tsum_norm h

theorem uniform (s : Finset OddPrime) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ B : ℕ in atTop,∀ z : OddPrime → ℂ, (∀ j∈s,‖z j‖=1) →
      ‖(∏ j∈s,trunc j.val (z j) B)-(∏ j∈s,z j*localValue j.val (z j))‖ ≤ ε := by
  let C := 1+∑ t∈s,radius t
  have hC : 1≤C := by dsimp [C];linarith only [sum_nonneg (s:=s) (fun i _ => radius_nonneg i)]
  let A := s.card*C^s.card
  have hA : 0≤A := by dsimp [A];positivity
  let δ := ε/(1+A)
  have hd : 0<δ := by dsimp [δ];positivity
  have H : ∀ᶠ B : ℕ in atTop,∀ j∈s,∀ z : ℂ,‖z‖=1 →
      ‖trunc j.val z B-z*localValue j.val z‖≤δ :=
    (eventually_all_finset s).mpr fun i _ => ThetaShiftedEulerSeries.uniform (gt_one i) hd
  filter_upwards [H] with B hB
  intro z hz
  have hr (i) (hi : i∈s) : radius i≤C := by
    have h := single_le_sum (f:=radius) (fun j _ => radius_nonneg j) hi
    dsimp [C];linarith
  apply (ThetaFiniteGeometricError.products s _ _ hC hd.le
    (fun i hi => (trunc_bound i (hz i hi) B).trans (hr i hi))
    (fun i hi => (shifted_bound i (hz i hi)).trans (hr i hi))
    (fun i hi => hB i hi _ (hz i hi))).trans
  change A*δ≤ε
  have id : (1+A)*δ=ε := by dsimp [δ];field_simp
  linarith only [id,hd]

def polyEnergy (s : Finset OddPrime) (B : ℕ) := ∏ t∈s,∑ n∈range B,coeff t.val n^2
def blockEnergy (s : Finset OddPrime) := ∏ t∈s,ThetaLocalConductorFactor.factor t.val
theorem limit (s : Finset OddPrime) : Tendsto (polyEnergy s) atTop (nhds (blockEnergy s)) := by
  apply tendsto_finsetProd
  intro t _
  simpa only [energy (gt_one t)] using (l2 (gt_one t)).hasSum.tendsto_sum_nat

#print axioms uniform
#print axioms limit
end
end Arxiv.«2501.03234».ThetaFinitePhaseApproximation
