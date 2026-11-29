import CunninghamSharpProgressionCount

/-! Discarding seeds at most the square root of the ambient cutoff preserves
the lower count and makes each surviving seed larger than the sieving primes. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset Filter Real BrunBlocks PrimeSeedSieve
open scoped Topology
noncomputable section

theorem discard_small_count (c : ℝ) (cp : 0 < c) (m : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ S : Finset ℕ, c*x/log x^m ≤ S.card →
      (c/2)*x/log x^m ≤ ((S.filter fun p => x.sqrt<p).card:ℝ) := by
  have small := (isLittleO_log_rpow_rpow_atTop (s:=1/2) (m:ℝ) (by norm_num)).bound
    (show 0 < c/4 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,eventually_ge_atTop 2] with x h two
  intro S bound
  have xp : (1:ℝ) < x := by exact_mod_cast (show 1<x by omega)
  have t := log_pos xp
  have approx : log (x:ℝ)^m ≤ c/4 * sqrt x := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg t.le _),
      ←Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] using h
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) x)
  have one : (1:ℝ) ≤ sqrt x := by simpa using Real.sqrt_le_sqrt xp.le
  have natle : (x.sqrt:ℝ) ≤ sqrt x := Real.nat_sqrt_le_real_sqrt
  have loss : (x.sqrt:ℝ)+1 ≤ (c/2)*x/log x^m := by
    apply (le_div_iff₀ (pow_pos t _)).mpr
    have v := mul_le_mul (show (x.sqrt:ℝ)+1 ≤ 2*sqrt x by linarith)
      approx (pow_nonneg t.le _) (by positivity : 0 ≤ 2*sqrt x)
    nlinarith only [v,congrArg (fun y : ℝ => c*y) sq]
  have subset : (S.filter fun n => ¬x.sqrt<n) ⊆ range (x.sqrt+1) := by
    intro n h
    have nh := (mem_filter.mp h).2
    exact mem_range.mpr (by omega)
  have card := card_filter_add_card_filter_not (s:=S) (fun p => x.sqrt<p)
  have upper := card_le_card subset
  rw [card_range] at upper
  have raw : (S.card:ℝ) ≤ ((S.filter fun p => x.sqrt<p).card:ℝ)+x.sqrt+1 := by
    exact_mod_cast (show S.card ≤ (S.filter fun p => x.sqrt<p).card+x.sqrt+1 by omega)
  have half : c*x/log x^m = 2*((c/2)*x/log x^m) := by ring
  linarith only [bound,raw,loss,half]

#print axioms discard_small_count
end
end CunninghamChain.PrimeModulusSieve
