import HosoyaSparsePrimeAssignments

/-! An unconditional lower count of distinct primes dividing upper-diagonal
values at prime indices. The counting denominator is the size cutoff for the divisors. -/

namespace Arxiv.«2211.10788».SparseFactors
open Finset Filter Real FactorMass
open scoped Topology

/-- The primes contributed by complete terms of size at most X at prime indices
through floor(log₂ X). Both searches are finite. -/
def primeIndexDivisors (X : ℕ) : Finset ℕ :=
  ((Nat.log 2 X).primesLE.filter fun q => lucasFibonacciSum q≤X).biUnion
    fun q => (lucasFibonacciSum q).primeFactors

theorem mem_primeIndexDivisors {p X : ℕ} :
    p∈primeIndexDivisors X ↔ ∃ q : ℕ, q≤Nat.log 2 X ∧ q.Prime ∧ lucasFibonacciSum q≤X ∧
      p∈(lucasFibonacciSum q).primeFactors := by
  simp [primeIndexDivisors,Nat.mem_primesLE,and_assoc]

private theorem theta_lower : ∀ᶠ n : ℕ in atTop, (n:ℝ)/4≤Chebyshev.theta n := by
  obtain ⟨C,bound⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have grow : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have root := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/8)),
      root.eventually_ge_atTop (8*|C|),eventually_ge_atTop 2] with n small big hn
  have nx : (2:ℝ)≤n := by exact_mod_cast hn
  have logsmall : log ((n:ℝ)+1)≤(1/8)*((n:ℝ)+1) := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (log_nonneg (by linarith : (1:ℝ)≤n+1)),
      abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1)] using small
  change 8*|C|≤√(n:ℝ) at big
  have loss := bound (n:ℝ)
  have sq := Real.sq_sqrt (by positivity : (0:ℝ)≤n)
  have a := mul_le_mul_of_nonneg_right big (sqrt_nonneg (n:ℝ))
  have b := mul_le_mul_of_nonneg_right (le_abs_self C) (sqrt_nonneg (n:ℝ))
  have c := Chebyshev.psi_ge n
  have two := mul_le_mul_of_nonneg_left (show (5:ℝ)/8≤log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg n)
  nlinarith only [loss,sq,a,b,c,two,logsmall,nx]

private def band (N : ℕ) := (16*N).primesLE \ N.primesLE

private theorem band_count : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ ((band N).card:ℝ)*log (16*N:ℕ) := by
  have grow : Tendsto (fun N : ℕ => 16*N) atTop atTop := tendsto_atTop.2 fun n =>
    (eventually_ge_atTop n).mono fun k hk => hk.trans (Nat.le_mul_of_pos_left k (by decide))
  filter_upwards [grow.eventually theta_lower,eventually_ge_atTop 1] with N high pos
  have inc : N.primesLE⊆(16*N).primesLE := fun p hp => Nat.mem_primesLE.mpr ⟨
    (Nat.le_of_mem_primesLE hp).trans (Nat.le_mul_of_pos_left N (by decide)),Nat.prime_of_mem_primesLE hp⟩
  have diff := sum_sdiff inc (f:=fun p : ℕ => log (p:ℝ))
  rw [←Chebyshev.theta_eq_sum_primesLE_log,←Chebyshev.theta_eq_sum_primesLE_log] at diff
  have weight (p : ℕ) (h : p∈band N) : log (p:ℝ)≤log (16*N:ℕ) := log_le_log
    (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1).pos)
    (by exact_mod_cast Nat.le_of_mem_primesLE (mem_sdiff.mp h).1)
  have tb := sum_le_sum weight
  simp only [sum_const,nsmul_eq_mul] at tb
  change (∑ p∈band N, log (p:ℝ))+Chebyshev.theta N=Chebyshev.theta (16*N:ℕ) at diff
  have lo := Chebyshev.theta_le_log4_mul_x (by positivity : 0≤(N:ℝ))
  have four : log (4:ℝ)≤2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith [log_two_lt_d9]
  have cost := mul_le_mul_of_nonneg_right four (Nat.cast_nonneg N)
  change ((16*N:ℕ):ℝ)/4≤_ at high
  simp only [Nat.cast_mul,Nat.cast_ofNat] at high diff
  linarith only [high,diff,tb,lo,cost,Nat.cast_nonneg (α:=ℝ) N]

private theorem bank_contains {N X q : ℕ} (limit : 2^(16*N+3)≤X) (hq : q∈band N) :
    (lucasFibonacciSum q).primeFactors⊆primeIndexDivisors X := by
  intro p hp
  have high := (upper_support_bounds.upper q).trans ((Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.add_le_add_right (Nat.le_of_mem_primesLE (mem_sdiff.mp hq).1) 3)).trans limit)
  exact mem_primeIndexDivisors.mpr ⟨q,(Nat.le_of_mem_primesLE (mem_sdiff.mp hq).1).trans
    ((by omega : 16*N≤16*N+3).trans (Nat.le_log_of_pow_le (by decide) limit)),
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1,high,hp⟩

theorem prime_index_band_lower : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, 2^(16*N+3)≤X →
    (N:ℝ) ≤ 136*((primeIndexDivisors X).card:ℝ)*log (16*N:ℕ) := by
  filter_upwards [band_count,eventually_ge_atTop 1] with N count hn
  intro X limit
  have inside : band N⊆Ico N (N+(15*N+1)) := by
    intro q h
    have hi := Nat.le_of_mem_primesLE (mem_sdiff.mp h).1
    have hp := Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    have out := (mem_sdiff.mp h).2
    exact mem_Ico.mpr ⟨by by_contra! fail;exact out (Nat.mem_primesLE.mpr ⟨fail.le,hp⟩),by omega⟩
  have cost := interval_share_budget (r:=0) (d:=1) (C:=68) upper_support_bounds (by decide) (by simpa)
    (band N) (primeIndexDivisors X) inside (by simp;omega)
  simp only [Nat.one_mul,Nat.zero_add,Nat.cast_ofNat] at cost
  have one (q) (hq : q∈band N) : (1:ℝ) ≤ share (primeIndexDivisors X) (lucasFibonacciSum q) :=
    (full_share (value_large upper_support_bounds (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).pos)).ge.trans
      (share_mono (bank_contains limit hq) _)
  have v := sum_le_sum one
  simp only [sum_const,nsmul_eq_mul,mul_one] at v
  have size : ((band N).card:ℝ) ≤ 136*((primeIndexDivisors X).card:ℝ) := by linarith only [v,cost]
  exact count.trans (mul_le_mul_of_nonneg_right size (log_natCast_nonneg _))

#print axioms mem_primeIndexDivisors
#print axioms prime_index_band_lower

end Arxiv.«2211.10788».SparseFactors
