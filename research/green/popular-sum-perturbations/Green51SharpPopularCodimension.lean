import Green51ApproximateSymmetry
import Green51ExactRadialCodimension
import Green51PopularThresholdGrowth

/-! # The exact near-half codimension for popular sums under nonsymmetric editing -/

open scoped Pointwise

namespace Green51PopularLayers

open Finset Filter Real Green50Downsets Green50Sharp Green53ParityThreshold Green51SymmetricLayers
open scoped Classical Topology Pointwise

def Law (c : ℝ) (b : ℕ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Cube n),
  NearlyInvariant A → 1/2 - c/sqrt (n:ℝ) < (A.dens:ℝ) →
  n ≤ maxCosetDim F (Cube n) (frequent A (reserve n (width n)) : Set (Cube n)) + b

theorem necessary {c : ℝ} (pos : 0 < c) {b : ℕ} (law : Law c b) : c*sqrt (2*π) < b := by
  apply Green51RadialBoundary.necessary pos
  filter_upwards [law] with n bound α dense upper
  let S : Set ℕ := {t | ∃ A : Finset (Cube n), PermutationInvariant A ∧ α ≤ (A.dens:ℝ) ∧
    maxCosetDim F (Cube n) (↑(A+A) : Set (Cube n)) = t}
  have full : PermutationInvariant (univ : Finset (Cube n)) := by intro σ x; simp
  obtain ⟨A,inv,large,hit⟩ := Nat.sInf_mem
    (show S.Nonempty from ⟨_,univ,full,by simpa using upper,rfl⟩)
  change _ = guaranteedRank n α at hit
  rw [← hit]
  exact (bound A (radial_near inv) (dense.trans_le large)).trans
    (Nat.add_le_add_right (maxCosetDim_mono F (Cube n) (frequent_subset A _)) _)

theorem sufficient {c : ℝ} (pos : 0 < c) {b : ℕ} (cut : c*sqrt (2*π) < b) : Law c b := by
  have spi : 0 < sqrt (2*π) := by positivity
  obtain ⟨d,cd,db⟩ := exists_between ((lt_div_iff₀ spi).mpr cut)
  have law := Green51RadialBoundary.sufficient (pos.trans cd) ((lt_div_iff₀ spi).mp db)
  obtain ⟨N,HN⟩ := exists_nat_gt (3/(d-c))
  filter_upwards [law,eventually_ge_atTop (N+1)] with n bound hn A near dense
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have root : 0 < sqrt (n:ℝ) := sqrt_pos.mpr np
  have factor : 3 < (d-c)*(n:ℝ) := by
    have h := (div_lt_iff₀ (sub_pos.mpr cd)).mp HN
    have le : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_left le (sub_nonneg.mpr cd.le)]
  have sqrtLE : sqrt (n:ℝ) ≤ n+1 := by
    apply (Real.sqrt_le_iff).mpr
    constructor <;> nlinarith [sq_nonneg (n:ℝ)]
  have eps : 3/((n:ℝ)+1)^2 < (d-c)/sqrt (n:ℝ) := by
    apply (div_lt_div_iff₀ (by positivity) root).mpr
    nlinarith [mul_lt_mul_of_pos_right factor (show (0:ℝ) < n+1 by positivity),
      mul_pos (sub_pos.mpr cd) (show (0:ℝ) < n+1 by positivity)]
  obtain ⟨R,inv,size,sub⟩ := near_core (by exact_mod_cast np) A near
  have large : 1/2 - d/sqrt (n:ℝ) < (R.dens:ℝ) := by rw [sub_div] at eps; linarith
  have up : (R.dens:ℝ) ≤ 1 := by exact_mod_cast R.dens_le_one
  have rank := Green51RadialBoundary.rank_le_input (α:=(R.dens:ℝ)) inv le_rfl
  exact (bound _ large up).trans (Nat.add_le_add_right (rank.trans
    (maxCosetDim_mono F (Cube n) sub)) _)

theorem optimal {c : ℝ} (pos : 0 < c) (b : ℕ) :
    Law c b ↔ ⌊c*sqrt (2*π)⌋₊+1 ≤ b := by
  rw [← Green51RadialBoundary.optimal_radial pos b]
  exact ⟨fun h => Green51RadialBoundary.sufficient pos (necessary pos h),
    fun h => sufficient pos (Green51RadialBoundary.necessary pos h)⟩

end Green51PopularLayers

#print axioms Green51PopularLayers.Law
#print axioms Green51PopularLayers.necessary
#print axioms Green51PopularLayers.sufficient
#print axioms Green51PopularLayers.optimal
