import CunninghamJonesSmallPrimeParts
import CunninghamJonesLogarithmicBudget

/-! An upper bound for the number of large primes dividing a single degree. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

theorem degree_large_prime_count {X j u : ℕ} (jp : 0<j) (jx : j≤X) (up : 0<u)
    (nlim : Nat.log 2 X<256*u^8) :
    (j.primeFactors.filter (2^(u^6)<·)).card≤256*u^2 := by
  let S := j.primeFactors.filter (2^(u^6)<·)
  have l : (2^(u^6))^S.card≤∏ p∈S,p := by
    simpa using prod_le_prod' (s:=S) (f:=fun _ => 2^(u^6)) (g:=id) (fun p hp => (mem_filter.mp hp).2.le)
  have dv : (∏ p∈S,p)∣j := (prod_dvd_prod_of_subset S j.primeFactors id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd j)
  have lb := (l.trans (Nat.le_of_dvd jp dv)).trans jx
  rw [←pow_mul] at lb
  have n := (Nat.le_log_iff_pow_le (by decide : 1<2) ((jp.trans_le jx).ne')).mpr lb
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos up : 0<u^6)
  calc _ ≤ Nat.log 2 X := n
       _ ≤ 256*u^8 := nlim.le
       _ = _ := by ring

#print axioms degree_large_prime_count
end
end CunninghamChain.JonesFactorCounting
