import FormalConjecturesUtil

/-! The number of zero products in a prime-power residue ring. -/
namespace WolstenholmePrime.BinomialRows
open Finset

theorem gcd_sum {n : ℕ} (pos : 0<n) : (∑ a ∈ range n, n.gcd a) =
    ∑ d ∈ n.divisors, d*(n/d).totient := by
  have into (a : ℕ) (_ : a ∈ range n) : n.gcd a ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,pos.ne'⟩
  rw [← sum_fiberwise_of_maps_to into (fun a => n.gcd a)]
  apply sum_congr rfl
  intro d hd
  calc
    _ = ∑ _a ∈ (range n).filter (fun a => n.gcd a=d), d :=
      sum_congr rfl fun a ha => (mem_filter.mp ha).2
    _ = _ := by rw [sum_const,smul_eq_mul,← Nat.totient_div_of_dvd (Nat.mem_divisors.mp hd).1,mul_comm]

theorem prime_power_gcd_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ a ∈ range (p^k), (p^k).gcd a)=p^k+k*((p-1)*p^(k-1)) := by
  rw [gcd_sum (pow_pos hp.pos _),Nat.sum_divisors_prime_pow hp,sum_range_succ]
  have h (j : ℕ) (hj : j ∈ range k) :
      p^j*((p^k)/(p^j)).totient = (p-1)*p^(k-1) := by
    have lt := mem_range.mp hj
    rw [Nat.pow_div lt.le hp.pos,show k-j=(k-j-1)+1 by omega,Nat.totient_prime_pow_succ hp]
    calc
      _ = (p-1)*(p^j*p^(k-j-1)) := by ring
      _ = _ := by rw [← pow_add,show j+(k-j-1)=k-1 by omega]
  rw [sum_congr rfl h]
  simp [Nat.pow_div (le_refl k) hp.pos,add_comm]

theorem zero_row_card {n : ℕ} [NeZero n] (x : ZMod n) :
    #{y : ZMod n | x*y=0}=n.gcd x.val := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) x.val
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card] at h
  convert h using 1
  rw [Fintype.card_subtype]
  simp [AddMonoidHom.mem_ker,nsmul_eq_mul]

theorem zero_product_count {p : ℕ} (hp : p.Prime) (k : ℕ) [NeZero (p^k)] :
    #{z : ZMod (p^k) × ZMod (p^k) | z.1*z.2=0} =
      p^k+k*((p-1)*p^(k-1)) := by
  let n := p^k
  change #{z : ZMod n × ZMod n | z.1*z.2=0}=_
  calc
    _ = ∑ x : ZMod n, #{y : ZMod n | x*y=0} := by
      simp only [card_filter,Fintype.sum_prod_type]
    _ = ∑ x : ZMod n, n.gcd x.val := sum_congr rfl fun x _ => zero_row_card x
    _ = ∑ i : Fin n, n.gcd ((ZMod.finEquiv n i).val) := ((ZMod.finEquiv n).toEquiv.sum_comp _).symm
    _ = ∑ a ∈ range n, n.gcd a := by
      have ev {m : ℕ} [NeZero m] (i : Fin m) : (ZMod.finEquiv m i).val=i.val := by
        cases m with
        | zero => exact Fin.elim0 i
        | succ m => rfl
      simpa only [ev] using Fin.sum_univ_eq_sum_range (fun a => n.gcd a) n
    _ = _ := prime_power_gcd_sum hp k

#print axioms WolstenholmePrime.BinomialRows.gcd_sum
#print axioms WolstenholmePrime.BinomialRows.prime_power_gcd_sum
#print axioms WolstenholmePrime.BinomialRows.zero_row_card
#print axioms WolstenholmePrime.BinomialRows.zero_product_count

end WolstenholmePrime.BinomialRows
