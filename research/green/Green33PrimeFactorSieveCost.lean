import Mathlib

/-! Two elementary uniform estimates for the cost of sieving the
distinct prime divisors of a cyclic order. -/
namespace Green33ParityVariance
open Finset

theorem totient_factor_cost (n:ℕ):n≤2^n.primeFactors.card*n.totient := by
  by_cases z:n=0
  · simp [z]
  let S:=n.primeFactors
  have rad: (∏ p∈S,p) ≤ 2^S.card*(∏ p∈S,(p-1)):=by
    rw [←prod_const (s:=S) 2,←prod_mul_distrib]
    apply prod_le_prod (fun _ _=>Nat.zero_le _)
    intro p hp
    have pos:2≤p:=(Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have allprod:=Nat.totient_mul_prod_primeFactors n
  have sub:=Nat.mul_le_mul_left n.totient rad
  have pos:0<∏ p∈S,(p-1):=prod_pos (fun p hp=>by
    have h:2≤p:=(Nat.prime_of_mem_primeFactors hp).two_le
    omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  change n*(∏ p∈S,(p-1))≤2^S.card*n.totient*(∏ p∈S,(p-1))
  calc
    _=n.totient*(∏ p∈S,p):=allprod.symm
    _≤_:=by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using sub

/-- For fixed b, the cost b^ω(n) is at most b^b n.
Taking b to be any positive power of four gives all subpower bounds
needed for the layer discrepancy. -/
theorem prime_count_cost (n b:ℕ) (pos:0<n) (one:1≤b) :
    b^n.primeFactors.card ≤ b^b*n := by
  let S:=n.primeFactors
  let L:=S.filter (fun p=>b≤p)
  let E:=S.filter (fun p=>¬b≤p)
  have sizes:L.card+E.card=S.card:=card_filter_add_card_filter_not (fun p=>b≤p)
  have small:E.card≤b:=by
    have sub:E⊆range b:=fun p h=>mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)
    exact (card_le_card sub).trans_eq (card_range b)
  have factor:b^L.card≤∏ p∈L,p:=by
    rw [←prod_const];apply prod_le_prod (fun _ _=>Nat.zero_le _)
    exact fun p hp=>(mem_filter.mp hp).2
  have product:(∏ p∈L,p)∣(∏ p∈S,p):=Finset.prod_dvd_prod_of_subset L S (fun p:ℕ=>p) (filter_subset ..)
  have whole:(∏ p∈L,p)≤n:=Nat.le_of_dvd pos (product.trans (Nat.prod_primeFactors_dvd n))
  change b^S.card≤_
  rw [←sizes,pow_add,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right one small) (factor.trans whole)

#print axioms prime_count_cost
end Green33ParityVariance
