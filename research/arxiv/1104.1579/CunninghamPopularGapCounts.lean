import CunninghamPopularGapLoss

/-! Uniform upper bound on pairs concentrated on a prescribed set of gaps. -/
namespace CunninghamChain.PopularGaps
open Finset Filter Real

/-- The total pair count supported on a sparse set of positive gaps is small
on the usual two-prime scale, uniformly over all prime subsets. -/
theorem sparse_prime_pairs : ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (A : Finset ℕ) (H : ℕ) (I : Finset ℕ), A⊆N.primesLE → I⊆range H →
    (∑ i∈I,((starts A (i+1)).card:ℝ))*(log N)^2 ≤
      C*N*(I.card+sqrt ((I.card:ℝ)*H)) := by
  obtain ⟨D,dp,loss⟩ := sparse_gap_loss
  refine ⟨32^2*(2+6*D),by positivity,?_⟩
  filter_upwards [OrbitIsolation.pair_sieve_cutoff,eventually_ge_atTop 2] with N cn hn
  intro A H I prime sub
  obtain ⟨z,hz,cut,lg,small⟩ := cn
  let L := log ((z:ℝ)+1)
  let V (i : ℕ) := (∏ q∈exceptional z (i+1),(1-1/(q:ℝ))⁻¹)^2
  let b (i : ℕ) : ℝ := (starts A (i+1)).card
  have each (i : ℕ) : b i*L^2 ≤ 2*N+6*N*V i := by
    have cap := prime_gap_bound prime (Nat.succ_pos i) hz cut
    push_cast at cap
    change ((z:ℝ)+1)*L^2≤2*N at small
    calc _ ≤ ((z:ℝ)+1)*L^2+6*V i*N := cap
         _ ≤ _ := by linarith only [small,show 6*V i*N=6*N*V i by ring]
  have total := sum_le_sum (s:=I) (fun i _ => each i)
  rw [←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at total
  let T := sqrt ((I.card:ℝ)*H)
  have t : 0≤T := sqrt_nonneg _
  have v := loss z H I sub
  change (∑ i∈I,V i) ≤ D*(I.card+T) at v
  have ln : 0≤log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have sb : 0≤∑ i∈I,b i := sum_nonneg fun i _ => Nat.cast_nonneg _
  calc
    _ ≤ (∑ i∈I,b i)*(32*L)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ln lg _) sb
    _ = 32^2*((∑ i∈I,b i)*L^2) := by ring
    _ ≤ 32^2*(I.card*(2*N)+6*N*D*(I.card+T)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply total.trans
      gcongr 1
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ)≤6*N)
    _ ≤ _ := by
      change _ ≤ 32^2*(2+6*D)*N*(I.card+T)
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) t]

#print axioms sparse_prime_pairs
end CunninghamChain.PopularGaps
