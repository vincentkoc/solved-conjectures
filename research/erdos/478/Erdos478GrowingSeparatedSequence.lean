import Erdos478SaturatedSeparatedPrimes

/-! # Growing deficits along a sequence of primes with separated collisions -/
namespace Erdos478.PrimeSpacing
open Filter Finset Real PowerIntervals
open scoped Classical
noncomputable section

theorem saturated_above (L m N : ℕ) (hm : 0<m) {b : ℝ} (hb : 0<b) (hb' : b<1) :
    ∃ p>N, p.Prime ∧ SaturatedGaps L m p ∧ ¬Cluster p (L+1) ⌊(p:ℝ)^b⌋₊ := by
  let α : ℝ := 1/2
  have ha : 0<α := by norm_num [α]
  have grow := ((tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (N:ℝ)
  obtain ⟨X,big,count⟩ := (grow.and
    (saturated_fixed_gaps L m hm hb hb' ha (by norm_num [α]))).exists
  change (N:ℝ)<(X:ℝ)^α at big
  have positive : (0:ℝ)<(X:ℝ)^α := lt_of_le_of_lt (Nat.cast_nonneg N) big
  have nonempty := Nat.cast_pos.mp (positive.trans_le count)
  obtain ⟨p,hp⟩ := card_pos.mp nonempty
  simp only [witnesses,mem_filter] at hp
  obtain ⟨hin,above,hs⟩ := hp
  exact ⟨p,Nat.cast_lt.mp (big.trans above),(Nat.mem_primesLE.mp hin).2,hs⟩

/-- The n-th prime in this sequence saturates every gap from 2 through n+1
and misses at least (n+2 choose 2)-1 nonzero residues. The prescribed spacing
exponent may vary with n and may approach one at any rate. -/
theorem growing_separated_sequence (m : ℕ) (hm : 0<m) (b : ℕ → ℝ)
    (hb : ∀ n, 0<b n) (hb' : ∀ n, b n<1) :
    ∃ P : ℕ → ℕ, StrictMono P ∧ ∀ n, (P n).Prime ∧ SaturatedGaps n m (P n) ∧
      ¬Cluster (P n) (n+1) ⌊(P n:ℝ)^(b n)⌋₊ := by
  let next (n N : ℕ) := Nat.find (saturated_above n m N hm (hb n) (hb' n))
  have step (n N : ℕ) : N<next n N ∧ (next n N).Prime ∧ SaturatedGaps n m (next n N) ∧
      ¬Cluster (next n N) (n+1) ⌊(next n N:ℝ)^(b n)⌋₊ :=
    Nat.find_spec (saturated_above n m N hm (hb n) (hb' n))
  let P : ℕ → ℕ := Nat.rec (next 0 0) (fun n p => next (n+1) p)
  refine ⟨P,strictMono_nat_of_lt_succ (fun n => (step (n+1) (P n)).1),?_⟩
  intro n
  cases n with
  | zero => exact (step 0 0).2
  | succ n => exact (step (n+1) (P n)).2

/-- Distinct canonical collisions of length at most K have starts more than
p^b apart whenever the corresponding cluster is absent. -/
theorem spacing_of_no_cluster {p K i j k l : ℕ} {b : ℝ}
    (no : ¬Cluster p K ⌊(p:ℝ)^b⌋₊) (a : Collision p i k) (a' : Collision p j l)
    (kl : k≤K) (ll : l≤K) (ij : i≤j) (diff : (i,k)≠(j,l)) : (p:ℝ)^b<j-i := by
  have far : ⌊(p:ℝ)^b⌋₊<j-i := by
    by_contra! small
    exact no ⟨i,j,k,l,a,a',kl,ll,ij,small,diff⟩
  simpa only [Nat.cast_sub ij] using Nat.lt_of_floor_lt far

#print axioms saturated_above
#print axioms growing_separated_sequence
#print axioms spacing_of_no_cluster
end
end Erdos478.PrimeSpacing
