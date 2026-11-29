import HosoyaPolynomialSharedPrimeMean
import HosoyaPolynomialDivisorDensity

/-! Uniformly in the Hosoya offset, almost all distinct prime factors of a
nonconstant polynomial value miss the whole recurrence value. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset Polynomial Filter Topology
open scoped Classical
noncomputable section

def factorCount (f : ℤ[X]) (n : ℕ) := (f.eval (n:ℤ)).natAbs.primeFactors.card

def missingCount (f : ℤ[X]) (r d n : ℕ) :=
  ((f.eval (n:ℤ)).natAbs.primeFactors.filter fun p => ¬p∣lucasFibonacciSum (r+d*n)).card

theorem partition_count (f : ℤ[X]) (r d n : ℕ) :
    missingCount f r d n + (sharedPrimes f r d n).card = factorCount f n := by
  simpa only [missingCount,sharedPrimes,factorCount,Nat.add_comm] using
    ((f.eval (n:ℤ)).natAbs.primeFactors.card_filter_add_card_filter_not
      (fun p => p∣lucasFibonacciSum (r+d*n)))

private theorem many_le {f : ℤ[X]} {r d k n : ℕ} (nz : f.eval (n:ℤ)≠0) (h : manyMissing f r d k n) :
    k≤factorCount f n := by
  obtain ⟨T,size,all⟩ := h
  exact size.trans (card_le_card (show T⊆(f.eval (n:ℤ)).natAbs.primeFactors from
    fun p hp => Nat.mem_primeFactors.mpr ⟨(all p hp).1,Int.natCast_dvd.mp (all p hp).2.1,
      Int.natAbs_ne_zero.mpr nz⟩))

def crowded (f : ℤ[X]) (r d X : ℕ) (L : ℝ) :=
  (range X).filter fun n => L≤((sharedPrimes f r d n).card:ℝ)

theorem crowded_bound {f : ℤ[X]} {r d X : ℕ} {C L : ℝ} (xp : 0<X) (lp : 0<L)
    (mean : ∑ n∈range X,((sharedPrimes f r d n).card:ℝ)≤C*X) :
    ((crowded f r d X L).card:ℝ)/X ≤ C/L := by
  let S := crowded f r d X L
  have bound : (S.card:ℝ)*L ≤ ∑ n∈range X,((sharedPrimes f r d n).card:ℝ) := by
    calc
      _ = ∑ _n∈S,L := by simp
      _ ≤ ∑ n∈S,((sharedPrimes f r d n).card:ℝ) := sum_le_sum fun n hn => (mem_filter.mp hn).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  exact (div_le_div_iff₀ (by exact_mod_cast xp) lp).mpr (bound.trans mean)

def deficient (f : ℤ[X]) (r d X : ℕ) (ε : ℝ) :=
  (range X).filter fun n => (missingCount f r d n:ℝ)<(1-ε)*factorCount f n

/-- The exceptional fraction tends to zero uniformly over the offset. The
fractional inequality also has its natural vacuous meaning at units and zeros. -/
theorem uniform_missing_fraction (f : ℤ[X]) (hd : 0<f.natDegree) (d : ℕ) (dp : 0<d)
    (ε : ℝ) (ep : 0<ε) : ∀ η : ℝ, 0<η → ∀ᶠ X : ℕ in atTop, ∀ r : ℕ,
    ((deficient f r d X ε).card:ℝ)/X<η := by
  obtain ⟨C,cn,mean⟩ := shared_prime_mean_bound f (ne_zero_of_natDegree_gt hd) d dp
  intro η hp
  obtain ⟨k,large⟩ := exists_nat_gt (2*C/(ε*η))
  have kp : 0<(k:ℝ) := (div_nonneg (by positivity) (mul_nonneg ep.le hp.le)).trans_lt large
  have small : C/(ε*k)<η/2 := (div_lt_iff₀ (mul_pos ep kp)).mpr (by
    nlinarith [(div_lt_iff₀ (mul_pos ep hp)).mp large])
  have old := (exceptional_density_zero f hd 0 1 k (by decide)).eventually_lt_const (half_pos hp)
  filter_upwards [old,eventually_ge_atTop 2] with X lim xp
  intro r
  have sub : deficient f r d X ε ⊆ exceptional f 0 1 k X ∪ crowded f r d X (ε*k) := by
    intro n hn
    obtain ⟨nx,bad⟩ := mem_filter.mp hn
    by_cases few : ¬manyMissing f 0 1 k n
    · exact mem_union_left _ (mem_filter.mpr ⟨nx,few⟩)
    have nz : f.eval (n:ℤ)≠0 := by
      intro z
      simp [missingCount,factorCount,z] at bad
    have lo : (k:ℝ)≤factorCount f n := by exact_mod_cast many_le nz (not_not.mp few)
    have identity : (missingCount f r d n:ℝ)+(sharedPrimes f r d n).card=factorCount f n := by
      exact_mod_cast partition_count f r d n
    exact mem_union_right _ (mem_filter.mpr ⟨nx,by nlinarith [mul_le_mul_of_nonneg_left lo ep.le]⟩)
  have two := crowded_bound (by omega : 0<X) (mul_pos ep kp) (mean r X xp)
  calc
    _ ≤ (((exceptional f 0 1 k X).card:ℝ)+(crowded f r d X (ε*k)).card)/X := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card sub).trans (card_union_le ..)
    _ < η := by rw [add_div];linarith

#print axioms partition_count
#print axioms crowded_bound
#print axioms uniform_missing_fraction
end
end Arxiv.«2211.10788».PolynomialEscape
