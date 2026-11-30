import BalancedPrimeOrderFrequency

/-! # The separate rounded-midpoint definition in the pinned first-order conjecture -/

open Finset Real Filter
open scoped Topology
namespace BalancedPrimes.WindowCount

open scoped Classical in
noncomputable def midpoints (N : ℕ) : Finset ℕ := (range N).filter fun n =>
  Prime ((primeAt n+primeAt (n+2))/2)

theorem midpoint_type : (type_of% BalancedPrimes.balanced_primes) ↔
    {n : ℕ | Prime ((primeAt n+primeAt (n+2))/2)}.Infinite := Iff.rfl

theorem midpoint_equivalence {n : ℕ} (hn : 0<n) :
    Prime ((primeAt n+primeAt (n+2))/2) ↔ 2*primeAt (n+1)=primeAt n+primeAt (n+2) := by
  have a := primeAt_strict (show n<n+1 by omega)
  have b := primeAt_strict (show n+1<n+2 by omega)
  have first : 2 ≤ primeAt 0 := (primeAt_prime 0).two_le
  have lo := primeAt_strict hn
  obtain ⟨u,hu⟩ := (primeAt_prime n).odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := (primeAt_prime (n+2)).odd_of_ne_two (by omega)
  let t := (primeAt n+primeAt (n+2))/2
  have e : 2*t = primeAt n+primeAt (n+2) := by dsimp [t]; omega
  constructor
  · intro pr
    let i := Nat.count Nat.Prime t
    have h : primeAt i=t := by rw [primeAt_eq]; exact Nat.nth_count (Nat.prime_iff.mpr pr)
    have li : n < i := primeAt_strict.lt_iff_lt.mp (by rw [h]; omega)
    have ri : i < n+2 := primeAt_strict.lt_iff_lt.mp (by rw [h]; omega)
    have eq : i=n+1 := by omega
    rw [eq] at h
    rw [h]; exact e
  · intro bal
    have eq : (primeAt n+primeAt (n+2))/2=primeAt (n+1) := by omega
    rw [eq]; exact Nat.prime_iff.mp (primeAt_prime _)

theorem midpoint_count (N : ℕ) : (midpoints N).card ≤ 1+(indices 1 (N+1)).card := by
  classical
  have cover : midpoints N ⊆ insert 0 ((midpoints N).erase 0) := fun n hn => by
    by_cases nz : n=0
    · simp [nz]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨nz,hn⟩)
  have bound := card_le_card_of_injOn (s:=(midpoints N).erase 0) (t:=indices 1 (N+1))
    (fun n => n+1) (by
      intro n hn
      obtain ⟨nz,hm⟩ := mem_erase.mp hn
      obtain ⟨hN,pr⟩ := mem_filter.mp hm
      have bal := (midpoint_equivalence (Nat.pos_of_ne_zero nz)).1 pr
      change n+1 ∈ indices 1 (N+1)
      refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hN; omega),by omega,?_⟩
      have one : Ioc 0 1 = ({1}:Finset ℕ) := by decide
      simp only [one,sum_singleton,show n+1-1=n by omega,show n+1+1=n+2 by omega,Nat.mul_one]
      exact bal)
    (by intro a _ b _ h; dsimp at h; omega)
  have c := (card_le_card cover).trans (card_insert_le _ _)
  omega

theorem midpoint_density :
    Tendsto (fun N : ℕ => ((midpoints N).card:ℝ)/N) atTop (𝓝 0) := by
  have den := (index_density (k:=1) (by decide)).comp (tendsto_add_atTop_nat 1)
  have one : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have two := one.add (tendsto_const_nhds (x:=(2:ℝ)) |>.mul den)
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ (by simpa using two)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have nr : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have c : ((midpoints N).card:ℝ) ≤ 1+(indices 1 (N+1)).card := by exact_mod_cast midpoint_count N
  change ((midpoints N).card:ℝ)/N ≤ (N:ℝ)⁻¹+2*(((indices 1 (N+1)).card:ℝ)/((N:ℝ)+1))
  rw [← one_div]
  have non := Nat.cast_nonneg (α:=ℝ) (indices 1 (N+1)).card
  have b : (1:ℝ)/N ≤ 2/(N+1) := (div_le_div_iff₀ np (by positivity)).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left b non
  calc
    _ ≤ (1+(indices 1 (N+1)).card:ℝ)/N := div_le_div_of_nonneg_right c np.le
    _ ≤ _ := by rw [add_div]; simp only [div_eq_mul_inv,one_mul] at h ⊢; linarith only [h]

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.midpoint_type
#print axioms BalancedPrimes.WindowCount.midpoint_equivalence
#print axioms BalancedPrimes.WindowCount.midpoint_count
#print axioms BalancedPrimes.WindowCount.midpoint_density
