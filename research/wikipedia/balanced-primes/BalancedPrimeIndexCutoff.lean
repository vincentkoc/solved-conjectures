import BalancedPrimeCutoffs
import BalancedPrimeBlockCoordinates
import Mathlib.NumberTheory.Chebyshev

/-! # Comparing the size of a prime with its index by an elementary Chebyshev bound -/

open Real Filter
namespace BalancedPrimes.WindowCount

theorem count_at_prime (n : ℕ) : (primeAt n).primeCounting=n+1 := by
  rw [primeAt_eq]
  exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n

theorem prime_cutoff_grows (k : ℕ) : Tendsto (fun N => primeAt (N+k)) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => n) _ tendsto_id
  intro n
  exact (Nat.le_add_right n k).trans (primeAt_strict.id_le _)

theorem prime_index_budget (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      (primeAt (N+k):ℝ) ≤ C*N*log (primeAt (N+k)) ∧
      log (primeAt (N+k)) ≤ 4*log N := by
  let C := 4/log 2
  have lp : (0:ℝ)<log 2 := log_pos (by norm_num)
  have up := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have c1 : 1 ≤ C := by change 1 ≤ 4/log 2; rw [le_div_iff₀ lp]; linarith
  refine ⟨C,c1,?_⟩
  have grow := prime_cutoff_grows k
  have realgrow : Tendsto (fun N => (primeAt (N+k):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have rootG := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp realgrow
  filter_upwards [eventually_ge_atTop (k+1),tendsto_natCast_atTop_atTop.eventually_ge_atTop C,
    grow.eventually_ge_atTop 2,rootG.eventually_ge_atTop C,
    realgrow.eventually (log_power_le (a:=1) (by norm_num : (0:ℝ)<1/2))]
    with N nlarge nC large rootC lroot
  let X := primeAt (N+k)
  have xpos : 0<(X:ℝ) := by exact_mod_cast (show 0<X from (by decide : 0<2).trans_le large)
  let R := (X:ℝ)^((1:ℝ)/2)
  have rr : R*R=(X:ℝ) := by dsimp [R]; rw [← rpow_add xpos]; norm_num
  have rp : 0<R := rpow_pos_of_pos xpos _
  have x1 : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X from (by decide : 1≤2).trans large)
  have xl : 0<log (X:ℝ) := log_pos (by exact_mod_cast (show 1<X from (by decide : 1<2).trans_le large))
  change (log (X:ℝ))^(1:ℝ) ≤ R at lroot
  rw [rpow_one] at lroot
  change C ≤ R at rootC
  have rc : 4 ≤ R*log 2 := (div_le_iff₀ lp).mp rootC
  have rb := mul_le_mul_of_nonneg_right rc rp.le
  have xbound : 4*R ≤ (X:ℝ)*log 2 := by rw [←rr]; linarith only [rb]
  have r1 : 1 ≤ R := c1.trans rootC
  have logplus : log ((X:ℝ)+1) ≤ log 2+log X := by
    rw [← log_mul (by norm_num) xpos.ne']
    apply log_le_log (by positivity); linarith
  have c := Chebyshev.pi_ge X
  have budget := (div_le_iff₀ xl).mp c
  change _ ≤ (X.primeCounting:ℝ)*log X at budget
  have eq : X.primeCounting=N+k+1 := count_at_prime _
  rw [eq] at budget
  push_cast at budget
  have nr : (k:ℝ)+1 ≤ N := by exact_mod_cast nlarge
  have piBound := mul_le_mul_of_nonneg_right nr xl.le
  have main : (X:ℝ) ≤ C*N*log X := by
    change (X:ℝ) ≤ (4/log 2)*N*log X
    have rearr : 4/log 2*(N:ℝ)*log X = (4*N*log X)/log 2 := by ring
    rw [rearr,le_div_iff₀ lp]
    linarith only [budget,piBound,logplus,lroot,xbound,r1,up]
  have rootbd : R ≤ C*N := by
    apply le_of_mul_le_mul_right (a:=R) _ rp
    calc
      _ = (X:ℝ) := rr
      _ ≤ C*N*log X := main
      _ ≤ _ := mul_le_mul_of_nonneg_left lroot (mul_nonneg (zero_le_one.trans c1) (Nat.cast_nonneg _))
  have nn : (0:ℝ)<N := by change C ≤ (N:ℝ) at nC; linarith
  change C ≤ (N:ℝ) at nC
  have rN : R ≤ (N:ℝ)*N := rootbd.trans (mul_le_mul_of_nonneg_right nC nn.le)
  have lg := log_le_log rp rN
  rw [log_mul nn.ne' nn.ne'] at lg
  dsimp only [R] at lg
  rw [log_rpow xpos] at lg
  exact ⟨main,by change log (X:ℝ) ≤ 4*log N; linarith only [lg]⟩

end BalancedPrimes.WindowCount

#print axioms BalancedPrimes.WindowCount.count_at_prime
#print axioms BalancedPrimes.WindowCount.prime_cutoff_grows
#print axioms BalancedPrimes.WindowCount.prime_index_budget
