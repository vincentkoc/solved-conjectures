import FiroozbakhtPrimeDoubling
import FiroozbakhtLongComparisons

/-! Every long comparison is eventually strict, uniformly in both endpoints. -/

open Finset Filter Real
open scoped Topology
namespace Firoozbakht.GlobalInversions

noncomputable def score (i : ℕ) : ℝ := weight i/(i+1)

/-- A pair failing a prescribed strict logarithmic bound. -/
def Steep (ε : ℝ) (i j : ℕ) : Prop :=
  ε*score i*((j:ℝ)-i) ≤ weight j-weight i

theorem score_tends_zero : Tendsto score atTop (𝓝 0) :=
  sublinear_of_doubling weight_mono (fun i => (weight_pos i).le) (by positivity) increment_budget

private theorem fixed_comparison {ε : ℝ} (ep : 0<ε) (i : ℕ) :
    ∀ᶠ j : ℕ in atTop, ¬ Steep ε i j := by
  have si : 0<score i := div_pos (weight_pos i) (by positivity)
  have limit := score_tends_zero.eventually_lt_const (half_pos (mul_pos ep si))
  filter_upwards [limit,eventually_ge_atTop (2*i+1)] with j small hj
  have wj := (div_lt_iff₀ (by positivity : (0:ℝ)<j+1)).mp small
  have half : ((j:ℝ)+1)/2 ≤ (j:ℝ)-i := by
    have bound : 2*(i:ℝ)+1 ≤ j := by exact_mod_cast hj
    linarith
  unfold Steep
  apply not_le.mpr
  linarith only [wj, mul_le_mul_of_nonneg_left half (mul_pos ep si).le, weight_pos i]

theorem localization {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, Steep ε i j → j < 2*i := by
  obtain ⟨I,far⟩ := eventually_atTop.mp
    (long_comparisons weight_mono weight_grows (by positivity) increment_budget ep)
  have short : ∀ᶠ j in atTop, ∀ i ∈ range I, ¬Steep ε i j :=
    (eventually_all_finset _).mpr fun i _ => fixed_comparison ep i
  filter_upwards [short] with j hj i inv
  by_contra! span
  by_cases small : i < I
  · exact hj i (mem_range.mpr small) inv
  · exact (far i (by omega) j span).not_ge inv

/-- Across the four doubling intervals needed to count inversions, the weight varies by O(1). -/
theorem local_variation : ∀ᶠ N : ℕ in atTop,
    weight (4*N)-weight (N/2) ≤ 4*log 64 := by
  obtain ⟨A,ha⟩ := eventually_atTop.mp increment_budget
  filter_upwards [eventually_ge_atTop (2*A+2)] with N hn
  let a := N/2
  have le : A ≤ a := by dsimp [a]; omega
  have h1 := ha a le
  have h2 := ha (2*a) (by omega)
  have h3 := ha (2*(2*a)) (by omega)
  have h4 := ha (2*(2*(2*a))) (by omega)
  have sm := weight_mono (show 4*N≤2*(2*(2*(2*a))) by dsimp [a]; omega)
  linarith only [h1,h2,h3,h4,sm]

#print axioms Firoozbakht.GlobalInversions.score_tends_zero
#print axioms Firoozbakht.GlobalInversions.localization
#print axioms Firoozbakht.GlobalInversions.local_variation
end Firoozbakht.GlobalInversions
