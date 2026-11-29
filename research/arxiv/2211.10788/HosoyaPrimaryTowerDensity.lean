import HosoyaTowerTruncation

/-! Relative prime density of the union over all powers of finitely many auxiliary primes. -/
namespace Arxiv.«2211.10788».PrimaryObstructions
open Filter Topology Finset Erdos478.GapDensity
open Arxiv.«2501.03234».ThetaNaturalPrimeMeans
open scoped Classical
noncomputable section

/-- Increasing limit of finite Galois-group proportions. -/
def towerDensity (s : Finset Nat.Primes) : ℝ := ⨆ r, finiteDensity s r

private theorem increasing (pit : DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes) :
    Monotone (finiteDensity s) := by
  intro r n le
  apply le_of_tendsto_of_tendsto' (finite_density_of_pit s r pit) (finite_density_of_pit s n pit)
  exact share_mono (fun _ _ => bounded_mono le)

private theorem bounded (pit : DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes) :
    BddAbove (Set.range (finiteDensity s)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨r,rfl⟩
  apply le_of_tendsto' (finite_density_of_pit s r pit)
  intro X
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast (card_filter_le ..).trans_eq (Nat.primesLE_card_eq_primeCounting X)

theorem truncations_tendsto_of_pit (pit : DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes) :
    Tendsto (finiteDensity s) atTop (𝓝 (towerDensity s)) :=
  tendsto_atTop_ciSup (increasing pit s) (bounded pit s)

/-- The exact finite proportions approximate the full chosen tower from below,
with error controlled by the next prime powers. -/
theorem error_of_inputs (pit : DegreeOnePrimeIdealTheorem) (ap : ProgressionMangoldt)
    (s : Finset Nat.Primes) {r : ℕ} (hr : 0<r) :
    0 ≤ towerDensity s - finiteDensity s r ∧ towerDensity s - finiteDensity s r ≤ tailBound s r := by
  refine ⟨sub_nonneg.mpr (le_ciSup (bounded pit s) r),sub_le_iff_le_add'.mpr ?_⟩
  obtain ⟨T,lim,upper⟩ := upper_approximation ap s hr
  apply ciSup_le
  intro n
  apply le_of_tendsto_of_tendsto' (finite_density_of_pit s n pit) ((finite_density_of_pit s r pit).add lim)
  exact fun X => (finite_le_tower_share s n X).trans (upper X)

/-- All positive powers are included. Only the set of auxiliary primes is finite. -/
theorem tower_density_of_inputs (pit : DegreeOnePrimeIdealTheorem) (ap : ProgressionMangoldt)
    (s : Finset Nat.Primes) : Tendsto (share (towerFailure s)) atTop (𝓝 (towerDensity s)) := by
  have finiteLim := truncations_tendsto_of_pit pit s
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨r,hr⟩ := (finiteLim.eventually_const_lt ha).exists
    filter_upwards [(finite_density_of_pit s r pit).eventually_const_lt hr] with X hX
    exact hX.trans_le (finite_le_tower_share s r X)
  · intro b hb
    have ev := ((tailBound_zero s).eventually_lt_const (sub_pos.mpr hb)).and (eventually_gt_atTop 0)
    obtain ⟨r,herr,hr⟩ := ev.exists
    obtain ⟨T,lim,upper⟩ := upper_approximation ap s hr
    have hle : finiteDensity s r ≤ towerDensity s := le_ciSup (bounded pit s) r
    have hlt : finiteDensity s r + tailBound s r < b := by linarith
    filter_upwards [((finite_density_of_pit s r pit).add lim).eventually_lt_const hlt] with X hX
    exact (upper X).trans_lt hX

#print axioms truncations_tendsto_of_pit
#print axioms error_of_inputs
#print axioms tower_density_of_inputs
end
end Arxiv.«2211.10788».PrimaryObstructions
