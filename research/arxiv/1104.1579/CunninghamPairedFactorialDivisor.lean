import CunninghamPairedForcedLevels
import CunninghamPairedProductValuations
import CunninghamJonesDyadicOrderLift

/-! At an ordinary primitive-root prime the exact minimum has Legendre's
factorial correction. The unit seed one realizes all level minima at once. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

theorem full_tower {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (full : orderOf (2:ZMod q)=q-1) (sq : orderOf (2:ZMod (q^2))=q*(q-1)) (j : ℕ) :
    orderOf (2:ZMod (q^(j+1)))=q^j*(q-1) := by
  cases j with
  | zero =>
    rw [show (0:ℕ)+1=1 by decide,pow_one,pow_zero,one_mul]
    exact full
  | succ j =>
    have cop := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) odd)).symm
    exact JonesAuxiliary.order_prime_power prime (prime.odd_of_ne_two (by omega)) (by decide) cop sq j

theorem ordinary_minimizer {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (full : orderOf (2:ZMod q)=q-1) (sq : orderOf (2:ZMod (q^2))=q*(q-1))
    (k : ℕ) {x : ℕ} (xp : 0<x) :
    (prefixProduct k 1).factorization q≤(prefixProduct k x).factorization q := by
  apply valuation_le_of_levels prime (by decide) xp
  rintro (_|j) ep
  · omega
  · have maxord := full_tower prime odd full sq j
    rw [←Nat.totient_prime_pow_succ prime] at maxord
    rw [level_at_one (one_lt_pow₀ prime.one_lt (by omega)),maxord]
    exact forced_level prime odd ep xp maxord k

theorem ordinary_value {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (full : orderOf (2:ZMod q)=q-1) (sq : orderOf (2:ZMod (q^2))=q*(q-1)) (k : ℕ) :
    (prefixProduct k 1).factorization q=k/(q-1)+(k/(q-1)).factorial.factorization q := by
  let m := k/(q-1)
  let B := prefixProduct k 1 + Nat.log q m + 1
  have bp : 0 < B := by dsimp [B];omega
  have big : prefixProduct k 1 < q^(B+1) := by
    have h := (Nat.lt_two_pow_self (n:=B+1)).trans_le (Nat.pow_le_pow_left prime.two_le _)
    exact lt_of_le_of_lt (by dsimp [B];omega) h
  have obs (j : ℕ) : levelHits (q^(j+1)) k 1=m/q^j := by
    rw [level_at_one (one_lt_pow₀ prime.one_lt (by omega)),full_tower prime odd full sq j,
      Nat.mul_comm (q^j),←Nat.div_div_eq_div_mul]
  have eq : (∑ e∈Ico 1 (B+1),levelHits (q^e) k 1)=∑ j∈Ico 0 B,m/q^j := by
    rw [←Finset.sum_Ico_add (fun e => levelHits (q^e) k 1) 0 B 1]
    exact sum_congr rfl (fun j _ => by simpa only [Nat.add_comm 1 j] using obs j)
  rw [prefix_valuation prime (by decide) k big,eq,Finset.sum_eq_sum_Ico_succ_bot bp]
  have lg : Nat.log q m<B := by dsimp [B];omega
  rw [←Nat.factorization_factorial prime lg]
  simp [m]

#print axioms ordinary_value
#print axioms ordinary_minimizer
end CunninghamChain.PairedFixedDivisor
