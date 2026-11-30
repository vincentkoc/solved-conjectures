import Green40HarmonicVolumeMoments
import Green40ResidueDensityEndpoints

/-! # Harmonic moments at successive optimal redundancies -/

open Finset Filter Topology Asymptotics Green40 Green40OptimalRedundancy
  Green40BallVolumeGrowth Green40ResidueLengthLimits Green40SupportingClassDensities
  Green40CapacityThresholds Green40FillingClassDensities Green40HarmonicVolumeMoments
open scoped Classical ENNReal

namespace Green40HarmonicSupportingValues

noncomputable def moment (R m N : ℕ) : ℝ :=
  ∑ n ∈ range N, (minDensity n R).toReal^m/n

noncomputable def boundary (R m d : ℕ) : ℝ :=
  volumePrefix R m (shortest R d)/((2:ℝ)^d)^m

theorem boundary_tendsto {R m : ℕ} (hr : 0 < R) (hm : 0 < m) (j : ℕ) :
    Tendsto (fun k => boundary R m (j+R*k)) atTop (𝓝 (classDensity R j^m/(R*m))) := by
  let n := fun k => shortest R (j+R*k)
  let s := R*m
  let A : ℝ := s*(R.factorial : ℝ)^m
  have sup : 0 < s := Nat.mul_pos hr hm
  have Apos : 0 < A := by dsimp [A]; positivity
  have nz : ∀ᶠ N : ℕ in atTop, (N : ℝ)^s/A ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    positivity
  have up : Tendsto n atTop atTop := (shortest_unbounded hr).comp (class_index_tendsto hr j)
  have rel := ((isEquivalent_iff_tendsto_one nz).mp (prefix_equiv hr hm)).comp up
  have norm := ((normalized_tendsto hr j).pow s).div_const (A*((2:ℝ)^j)^m)
  have lim := rel.mul norm
  rw [one_mul] at lim
  have result : (coefficient R j)^s/(A*((2:ℝ)^j)^m) = classDensity R j^m/(R*m) := by
    dsimp [s,A,classDensity]
    rw [pow_mul]
    push_cast
    ring
  rw [result] at lim
  apply lim.congr'
  filter_upwards [up.eventually_ge_atTop 1] with k hk
  change (volumePrefix R m (n k)/((n k : ℝ)^s/A)) *
    (((n k : ℝ)/2^k)^s/(A*((2:ℝ)^j)^m)) = volumePrefix R m (n k)/((2:ℝ)^(j+R*k))^m
  have npos : 0 < (n k : ℝ) := by exact_mod_cast hk
  rw [pow_add,mul_pow,div_pow,←pow_mul,←pow_mul,show k*s=R*k*m by dsimp [s];ring]
  field_simp
  simp only [←pow_mul]

theorem plateau {N R d : ℕ} (hr : 0 < R) (lo : shortest R d ≤ N) (hi : N < shortest R (d+1)) :
    capacity R N = d := by
  have one := (shortest_le_iff hr d N).mp lo
  have two : ¬d+1 ≤ capacity R N := fun h => (not_le_of_gt hi) ((shortest_le_iff hr (d+1) N).mpr h)
  omega

theorem shortest_mono {R : ℕ} (hr : 0 < R) : Monotone (shortest R) := fun _ _ le =>
  (shortest_le_iff hr ..).mpr (le.trans (maximal (shortest_admits hr _)))

theorem moment_step {R : ℕ} (hr : 0 < R) (m d : ℕ) :
    moment R m (shortest R (d+1))-moment R m (shortest R d) =
      2^m*boundary R m (d+1)-boundary R m d := by
  let a := shortest R d
  let b := shortest R (d+1)
  have order : a ≤ b := shortest_mono hr (Nat.le_succ d)
  have equal : ∀ i ∈ Ico a b, (minDensity i R).toReal^m/i =
      ((vol R i : ℝ)^m/i)/((2:ℝ)^d)^m := by
    intro i hi
    have cap := plateau hr (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    rw [minDensity_real,cap,ENNReal.toReal_ofReal (by positivity),div_pow]
    ring
  have calcSum := Finset.sum_congr rfl equal
  rw [←Finset.sum_div] at calcSum
  have hi (f : ℕ → ℝ) : ∑ i ∈ Ico a b, f i = (∑ i ∈ range b, f i) - ∑ i ∈ range a, f i := by
    have id := Finset.sum_range_add_sum_Ico f order
    linarith
  rw [hi,hi] at calcSum
  change (∑ i ∈ range b, (minDensity i R).toReal^m/i) - (∑ i ∈ range a, (minDensity i R).toReal^m/i) = _
  rw [calcSum]
  change (volumePrefix R m b-volumePrefix R m a)/((2:ℝ)^d)^m =
    2^m*(volumePrefix R m b/((2:ℝ)^(d+1))^m) - volumePrefix R m a/((2:ℝ)^d)^m
  rw [pow_succ,mul_pow,sub_div]
  field_simp

#print axioms boundary_tendsto
#print axioms plateau
#print axioms moment_step
end Green40HarmonicSupportingValues
