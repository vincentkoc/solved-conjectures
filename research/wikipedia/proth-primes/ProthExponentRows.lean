import FormalConjectures.Wikipedia.ProthPrime

/-! # Distinct exponent rows of the canonical Proth primes -/

open Finset
namespace ProthPrime.Counting

def row (n K : ℕ) := (range K).filter fun k => k % 2 = 1 ∧ (k * 2^n+1).Prime

theorem valuation {k : ℕ} (hk : Odd k) (n : ℕ) :
    (k*2^n).factorization 2 = n := by
  rw [Nat.factorization_mul hk.pos.ne' (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd]
  · simp
  · exact fun h => (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr h)

theorem row_unique {j k m n : ℕ} (hj : Odd j) (hk : Odd k)
    (h : j*2^m+1 = k*2^n+1) : m=n ∧ j=k := by
  have he : j*2^m=k*2^n := by omega
  have hm : m=n := (valuation hj m).symm.trans ((congrArg (fun x : ℕ => x.factorization 2) he).trans (valuation hk n))
  subst n
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^m) he⟩

theorem prime_iff_row {p : ℕ} : IsProthPrime p ↔
    ∃ n ≥ 1, ∃ k ∈ row n (2^n), p=k*2^n+1 := by
  constructor
  · rintro ⟨hp,k,n,hk,hn,hkn,rfl⟩
    exact ⟨n,hn,k,mem_filter.mpr ⟨mem_range.mpr hkn,Nat.odd_iff.mp hk,hp⟩,rfl⟩
  · rintro ⟨n,hn,k,hk,rfl⟩
    obtain ⟨hr,ho,hp⟩ := mem_filter.mp hk
    exact ⟨hp,k,n,Nat.odd_iff.mpr ho,hn,mem_range.mp hr,rfl⟩

theorem original_type : (type_of% ProthPrime.infinitely_many_proth_primes) ↔
    {p : ℕ | IsProthPrime p}.Infinite := Iff.rfl

end ProthPrime.Counting

#print axioms ProthPrime.Counting.valuation
#print axioms ProthPrime.Counting.row_unique
#print axioms ProthPrime.Counting.prime_iff_row
#print axioms ProthPrime.Counting.original_type
