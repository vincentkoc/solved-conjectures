import NearSquarePrimitiveDivisors

/-! Large prime factors in a window have multiplicity one and distinguish their inputs. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset

theorem large_unique {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dp : p ∣ n^2+1) (dq : q ∣ n^2+1) (lp : n+1 ≤ p) (lq : n+1 ≤ q)
    (hn : 0<n) : p=q := by
  by_contra e
  have both := Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr e) dp dq
  have size := Nat.le_of_dvd (show 0<n^2+1 by positivity) both
  have prod := Nat.mul_le_mul lp lq
  nlinarith

theorem large_multiplicity {n p : ℕ} (hp : p.Prime) (dp : p ∣ n^2+1)
    (large : n<p) (hn : 0<n) : (n^2+1).factorization p = 1 := by
  have nz : n^2+1≠0 := by positivity
  have low := (hp.dvd_iff_one_le_factorization nz).mp dp
  by_contra e
  have high : 2 ≤ (n^2+1).factorization p := by omega
  have size := Nat.le_of_dvd (show 0<n^2+1 by positivity) ((hp.pow_dvd_iff_le_factorization nz).mpr high)
  have prod := Nat.mul_self_le_mul_self (Nat.succ_le_of_lt large)
  nlinarith

theorem large_distinguishes {p n m X : ℕ} (hp : p.Prime) (large : 2*X<p)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (nX : n ≤ X) (mX : m ≤ X)
    (dn : p ∣ n^2+1) (dm : p ∣ m^2+1) : n=m := by
  by_contra e
  rcases lt_or_gt_of_ne e with lt|lt
  · exact ((primitive_iff hm).mpr ⟨hp,dm,by omega⟩).2.2 n lt dn
  · exact ((primitive_iff hn).mpr ⟨hp,dn,by omega⟩).2.2 m lt dm

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.large_unique
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.large_multiplicity
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.large_distinguishes

end PrimesAndPerfectSquares.PrimitiveFactors
