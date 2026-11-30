import Green45AlmostPrimeMass
import HosoyaPrimeHarmonicBounds

/-! # Lower counts for almost primes at all sufficiently large interval lengths -/

namespace Green45AlmostPrimeGrowth

open Finset Real Filter Green45AlmostPrimeMass Green45AlmostPrimeRecurrence
open scoped Topology

theorem chebyshev_from_six {n : ℕ} (hn : 6 ≤ n) :
    log 2 / 2*n ≤ (n.primeCounting:ℝ)*log n := by
  have power : (n+1)^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ (2:ℕ) n]
      nlinarith only [ih,hn,Nat.mul_le_mul_right n hn]
  have hlog := log_le_log (by positivity : 0 < ((n:ℝ)+1)^2)
    (by exact_mod_cast power : ((n:ℝ)+1)^2 ≤ (2:ℝ)^n)
  rw [log_pow,log_pow] at hlog
  have lower := (div_le_iff₀ (log_pos (by exact_mod_cast (show 1 < n by omega)))).mp (Chebyshev.pi_ge n)
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem root_bracket {k X : ℕ} (kp : k ≠ 0) (large : 6^k ≤ X) :
    ∃ B : ℕ, 6 ≤ B ∧ B^k ≤ X ∧ X < (B+1)^k := by
  let B := Nat.findGreatest (fun b => b^k ≤ X) X
  have six := (Nat.le_self_pow kp 6).trans large
  have low : 6 ≤ B := Nat.le_findGreatest six large
  refine ⟨B,low,Nat.findGreatest_spec (P:=fun b => b^k ≤ X) six large,?_⟩
  by_contra! small
  have bound := (Nat.le_self_pow kp (B+1)).trans small
  have contra : B+1 ≤ B := Nat.le_findGreatest bound small
  omega

theorem log_mass {k B X : ℕ} (kp : 0 < k) (two : 2 ≤ B) (xp : 1 < X)
    (upper : X ≤ (B+1)^k) : log (log X) ≤ log k + primeMass B + 2 := by
  have br : (1:ℝ) < B+1 := by exact_mod_cast (by omega : 1 < B+1)
  have xr : (1:ℝ) < X := by exact_mod_cast xp
  have kr : (0:ℝ) < k := by exact_mod_cast kp
  have t := log_le_log (by linarith : (0:ℝ) < X) (by exact_mod_cast upper : (X:ℝ) ≤ (B+1)^k)
  rw [log_pow] at t
  have u := log_le_log (log_pos xr) t
  rw [log_mul kr.ne' (log_pos br).ne'] at u
  have weight := Arxiv.«2211.10788».DivisorWindows.log_log_le_prime_weight (show 1 ≤ B by omega)
  have cmp : (∑ p ∈ (B+1).primesBelow, 1/((p:ℝ)+1)) ≤ primeMass B := by
    change (∑ p ∈ B.primesLE, 1/((p:ℝ)+1)) ≤ ∑ p ∈ B.primesLE, (p:ℝ)⁻¹
    apply sum_le_sum
    intro p hp
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos) (by linarith)
  linarith

/-- An elementary one-sided Landau bound for at most r+1 distinct factors.
The exponent r is available for every sufficiently large X. -/
theorem witnesses_grow (r : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c*X*(log (log X))^r ≤ (witnesses (r+1) X).card * log X := by
  let k := r+1
  let K : ℝ := 2^r*(k.factorial:ℝ)
  let v : ℝ := log 2/2
  have vp : 0 < v := by dsimp [v]; positivity
  have Kp : 0 < K := by dsimp [K]; positivity
  refine ⟨v/(K*2^r),by positivity,?_⟩
  have tend := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [eventually_ge_atTop (6^k),tend.eventually_ge_atTop (2*(log k+2))] with X large big
  have kp : 0 < k := Nat.succ_pos _
  obtain ⟨B,six,low,high⟩ := root_bracket kp.ne' large
  have bx := (Nat.le_self_pow kp.ne' B).trans low
  have xr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have lx := log_pos xr
  have data (n : ℕ) (bn : B ≤ n) (nx : n ≤ X) : v/log X * n ≤ (n.primeCounting:ℝ) := by
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have lower := chebyshev_from_six (six.trans bn)
    have cmp := mul_le_mul_of_nonneg_left (log_le_log np (by exact_mod_cast nx : (n:ℝ)≤X)) (Nat.cast_nonneg (α:=ℝ) n.primeCounting)
    rw [div_mul_eq_mul_div,div_le_iff₀ lx]
    exact lower.trans cmp
  have raw := count_lower (by omega : 0 < B) (div_nonneg vp.le lx.le) data r X low le_rfl
  have mass := log_mass kp (by omega : 2 ≤ B) (by omega : 1 < X) high.le
  change 2*(log k+2) ≤ log (log X) at big
  have lpos : 0 ≤ log (log X) := by linarith [log_nonneg (by exact_mod_cast kp : (1:ℝ) ≤ k)]
  have pw := pow_le_pow_left₀ lpos (show log (log X) ≤ 2*primeMass B by linarith) r
  rw [mul_pow] at pw
  have raw' : v*X*(primeMass B)^r ≤ K*(witnesses k X).card*log X := by
    rw [← div_le_iff₀ lx]
    change v / log X * X * primeMass B ^ r ≤ K * ((witnesses k X).card:ℝ) at raw
    exact (by ring : v * X * primeMass B ^ r / log X = v / log X * X * primeMass B ^ r).le.trans raw
  have washed := mul_le_mul_of_nonneg_left pw (show 0 ≤ v*X by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<K*2^r)]
  calc
    _ ≤ (2:ℝ)^r*(v*X*(primeMass B)^r) := washed.trans_eq (by ring)
    _ ≤ (2:ℝ)^r*(K*(witnesses k X).card*log X) := by gcongr
    _ = _ := by ring

end Green45AlmostPrimeGrowth

#print axioms Green45AlmostPrimeGrowth.chebyshev_from_six
#print axioms Green45AlmostPrimeGrowth.root_bracket
#print axioms Green45AlmostPrimeGrowth.log_mass
#print axioms Green45AlmostPrimeGrowth.witnesses_grow
