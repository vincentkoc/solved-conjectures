import HosoyaSplitOrderConvergence
import HosoyaPrimeIndexStrataEnclosure

/-! Rational upper and lower certificates for the full candidate density. -/
namespace Arxiv.«2211.10788».SplitPrimeIndex
open Finset Filter Topology PrimeIndexStrata OddHosoyaAction
noncomputable section

theorem total_enclosure : (27/100:ℝ)<totalDensity ∧ totalDensity<7/25 := by
  let c : ℝ := (75965/173964)/(4829/12426)
  have pos : 0<c := by norm_num [c]
  have value : totalDensity=c*coveredDensity := by
    unfold totalDensity c coveredDensity stratumDensity scale
    ring
  have cert : (27/100:ℝ)<c*(partialCovered 61*60/62) ∧ c*partialCovered 67<7/25 := by
    rw [covered_range,covered_range]
    norm_num [c,prod_range_succ,localStep,fullMass,Nat.odd_iff]
  have lo : partialCovered 61*60/62≤coveredDensity := by
    apply ge_of_tendsto covered_limit
    filter_upwards [eventually_ge_atTop 61] with m hm
    have x : (61:ℝ) ≤ m := by exact_mod_cast hm
    have ratio : 1 ≤ ((m:ℝ)+1)/(m-1) := (one_le_div (by linarith)).mpr (by linarith)
    exact (le_mul_of_one_le_right (by have := covered_nonneg 61; positivity : 0 ≤ partialCovered 61*60/62) ratio).trans (covered_telescope hm)
  have hi : coveredDensity≤partialCovered 67 := by
    apply le_of_tendsto covered_limit
    filter_upwards [eventually_ge_atTop 67] with m hm
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [covered_step]
      exact (mul_le_of_le_one_right (covered_nonneg _) (weight_comparison (by omega : 3 ≤ m+1)).2).trans ih
  rw [value]
  exact ⟨cert.1.trans_le (mul_le_mul_of_nonneg_left lo pos.le),(mul_le_mul_of_nonneg_left hi pos.le).trans_lt cert.2⟩

#print axioms total_enclosure
end
end Arxiv.«2211.10788».SplitPrimeIndex
