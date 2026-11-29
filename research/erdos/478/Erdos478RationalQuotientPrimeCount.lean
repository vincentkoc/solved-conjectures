import Erdos478AnchorQuotientBudget
import Erdos478PrimeSpacingDensity

/-! # Natural density of accidental quotient coincidences at moving rational anchors -/
namespace Erdos478.AnchorQuotients
open Finset Real Filter Topology
open scoped Classical
noncomputable section

/-- The class (1,0) contains every denominator because the factorization of every natural number has zero coefficient at 1.
Only pairs with nonzero rational determinant enter the exceptional event. -/
def exceptional (Q H : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter (fun p => Hit 1 0 p (Q p) (H p))

theorem high_count {Q H : ℕ → ℕ} (qm : Monotone Q) (hm : Monotone H) {X : ℕ}
    (q : 0<Q X) (h : 0<H X) {Y : ℝ} (yp : 0<Y) :
    (((exceptional Q H X).filter (fun p : ℕ => Y≤p)).card:ℝ)*log Y≤cost (Q X) (H X) := by
  let S := (exceptional Q H X).filter fun p : ℕ => Y≤p
  have single (p : ℕ) (m : p∈S) : log Y≤score 1 0 p (Q X) (H X)*log p := by
    obtain ⟨e,big⟩ := mem_filter.mp m
    obtain ⟨inside,hit⟩ := mem_filter.mp e
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp inside
    have charge := hit_charge prime (qm le) (hm le) hit
    have l : 0≤log (p:ℝ) := log_nonneg (Nat.one_le_cast.mpr prime.one_le)
    exact (log_le_log yp big).trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right charge l))
  change (S.card:ℝ)*log Y≤_
  calc (S.card:ℝ)*log Y=∑ _p∈S,log Y := by simp
       _≤_ := (sum_le_sum single).trans (score_budget S q h)

theorem exact_density {Q H : ℕ → ℕ} (qm : Monotone Q) (hm : Monotone H)
    (qp : ∀ᶠ X : ℕ in atTop,0<Q X) (hp : ∀ᶠ X : ℕ in atTop,0<H X)
    (growth : Tendsto (fun X : ℕ => cost (Q X) (H X)/X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((exceptional Q H X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply PrimeSpacing.density_zero_of_count _ growth
  filter_upwards [qp,hp,eventually_ge_atTop 2] with X q h x
  apply PrimeSpacing.count_from_high (by omega)
  exact high_count qm hm q h (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))

#print axioms high_count
#print axioms exact_density
end
end Erdos478.AnchorQuotients
