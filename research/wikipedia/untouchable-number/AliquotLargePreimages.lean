import FormalConjectures.Wikipedia.UntouchableNumber

/-! Large preimages of odd proper-divisor sums. -/
namespace UntouchableNumber.InverseEdge

open Finset

def aliquot (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

theorem original_preimage (m : ℕ) : ¬ m.IsUntouchable ↔ ∃ n, aliquot n=m := by
  classical
  simp [Nat.IsUntouchable,aliquot]

theorem prime_product_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (dif : p≠q) :
    aliquot (p*q) = p+q+1 := by
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr dif
  have eq := cop.sum_divisors_mul
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at eq
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hq] at eq
  unfold aliquot
  nlinarith

private theorem prime_square_sum {p : ℕ} (hp : p.Prime) : aliquot (p*p)=p+1 := by
  rw [← sq]
  unfold aliquot
  simp [Nat.properDivisors_prime_pow hp, Finset.sum_range_succ, Nat.add_comm]

theorem large_preimage {n m : ℕ} (hm : 3 < m) (odd : Odd m) (sum : aliquot n=m)
    (large : m^3 < n^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n=p*q ∧ m=p+q+1 := by
  have nn : 1 < n := by
    by_contra! h
    interval_cases n <;> simp [aliquot] at sum <;> omega
  have nc : ¬ n.Prime := fun h => by
    change _=m at sum
    have u := Nat.sum_properDivisors_eq_one_iff_prime.mpr h
    change aliquot n=1 at u
    omega
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,eq⟩ := Nat.minFac_dvd n
  change n=p*q at eq
  have hq0 : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp_all
  have qp : q∣n := ⟨p,by rw [eq,Nat.mul_comm]⟩
  have pq : p ≤ q := Nat.minFac_le_of_dvd hq0 qp
  have qmem : q∈n.properDivisors := Nat.mem_properDivisors.mpr ⟨qp,by nlinarith [hp.two_le]⟩
  have le : q ≤ m := sum ▸ (Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) qmem)
  have hq : q.Prime := by
    by_contra notp
    have t := Nat.minFac_sq_le_self (by omega : 0 < q) notp
    have qf := Nat.minFac_prime (show q≠1 by omega)
    have fac : p ≤ q.minFac := Nat.minFac_le_of_dvd qf.two_le ((Nat.minFac_dvd q).trans qp)
    have small : p^2 ≤ q := (Nat.pow_le_pow_left fac 2).trans t
    have contradiction : n^2 ≤ m^3 := calc
      n^2 = p^2*q^2 := by rw [eq]; ring
      _ ≤ q*q^2 := Nat.mul_le_mul_right _ small
      _ = q^3 := by ring
      _ ≤ m^3 := Nat.pow_le_pow_left le 3
    omega
  have lt : p < q := by
    by_contra! h
    have same : q=p := by omega
    rw [eq,same,prime_square_sum hp] at sum
    have not2 : p≠2 := by omega
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two not2
    obtain ⟨l,hl⟩ := odd
    omega
  exact ⟨p,q,hp,hq,lt,eq,by rw [← sum,eq,prime_product_sum hp hq lt.ne]⟩

#print axioms UntouchableNumber.InverseEdge.original_preimage
#print axioms UntouchableNumber.InverseEdge.prime_product_sum
#print axioms UntouchableNumber.InverseEdge.large_preimage

end UntouchableNumber.InverseEdge
