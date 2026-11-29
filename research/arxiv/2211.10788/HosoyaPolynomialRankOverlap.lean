import HosoyaPolynomialDivisorSpacing
import HosoyaReciprocalRankTail

/-! A fixed polynomial root residue shares a prime with a Hosoya progression
at a frequency bounded by the reciprocal Fibonacci return rank. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset IndexDivisors

private theorem scaled_congruence {p r d a X i j : ℕ} (hp : p.Prime) (away : p≠5)
    (hi : i∈overlap r d a p X) (hj : j∈overlap r d a p X) (le : i≤j) :
    d*i ≡ d*j [MOD p*returnRank p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,ic,iv⟩ := mem_filter.mp hi
  obtain ⟨_,jc,jv⟩ := mem_filter.mp hj
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' le).mp (ic.trans jc.symm)
  have step : i+p*t=j := by omega
  have hit : p∣lucasFibonacciSum ((r+d*i)+(d*p)*t) := by
    rw [←step] at jv
    simpa [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using jv
  have fib := (fibonacciStepRank_dvd_iff p (d*p) t).mp ((lucasFibonacciSum_dvd_after_hit_iff iv (d*p) t).mp hit)
  have stripped : p∣Nat.fib (d*t) := (fib_frobenius_dvd away 1 _).mp
    (by simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using fib)
  have rk : returnRank p∣d*t := by
    rw [returnRank,dif_neg hp.ne_zero,fibonacciStepRank_dvd_iff,one_mul]
    exact stripped
  obtain ⟨v,ev⟩ := rk
  apply (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left d le)).mpr
  refine ⟨v,?_⟩
  rw [←Nat.mul_sub,ht]
  calc
    d*(p*t) = p*(d*t) := by ring
    _ = p*returnRank p*v := by rw [ev];ring

theorem overlap_rank_bound {p : ℕ} (hp : p.Prime) (away : p≠5)
    (r d a X : ℕ) (dp : 0<d) :
    ((overlap r d a p X).card:ℝ) ≤ (d:ℝ)*X*rankWeight p+1 := by
  let M := p*returnRank p
  have inj := card_le_card_of_injOn (s:=overlap r d a p X) (t:=range (d*X/M+1))
    (fun n : ℕ => d*n/M)
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.mul_le_mul_left d (mem_range.mp (mem_filter.mp hn).1).le))))
    (by
      intro i hi j hj eq
      have rem : d*i%M=d*j%M := by
        rcases le_total i j with le|ge
        · exact scaled_congruence hp away hi hj le
        · exact (scaled_congruence hp away hj hi ge).symm
      have e := Nat.mod_add_div (d*i) M
      change d*i/M=d*j/M at eq
      rw [rem,eq] at e
      exact Nat.eq_of_mul_eq_mul_left dp (e.symm.trans (Nat.mod_add_div ..)))
  rw [card_range] at inj
  have cast : ((overlap r d a p X).card:ℝ) ≤ ((d*X/M:ℕ):ℝ)+1 := by exact_mod_cast inj
  apply cast.trans (add_le_add_left _ _)
  simpa [rankWeight,M,div_eq_mul_inv] using (Nat.cast_div_le (α:=ℝ) (m:=d*X) (n:=M))

#print axioms overlap_rank_bound
end Arxiv.«2211.10788».PolynomialEscape
