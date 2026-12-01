import Erdos424RamifiedProgressionSteps

/-! A single pair of generated integers supplies both units and a translation
of greatest common divisor six at every prescribed modulus. -/

namespace Erdos424LocalUnitPair

open Erdos424 Erdos424LocalMultiplierPowers Erdos424RamifiedProgressionSteps

theorem comparison (n : ℕ) : first n < second n := by
  rw [first_formula]
  have h := second_formula n
  have hp : 0 < (3:ℕ)^n := by positivity
  have hle : 2^n ≤ (3:ℕ)^n := Nat.pow_le_pow_left (by decide) _
  nlinarith [Nat.one_le_pow n 3 (by decide)]

theorem chosen (M : ℕ) (hM : 0 < M) :
    ∃ u v : ℕ, u ∈ generatedSet ∧ v ∈ generatedSet ∧ u < v ∧
      Nat.Coprime (6*M) u ∧ Nat.Coprime (6*M) v ∧ Nat.gcd (v-u) (6*M) = 6 ∧
      u % 6 = 5 ∧ v % 6 = 5 := by
  let n := (6*M+6).factorial
  have h6 : 6 ∣ n := Nat.dvd_factorial (by decide) (by omega)
  have hn : 2 ≤ n := by
    have hp := Nat.factorial_pos (6*M+6)
    have hle := Nat.le_of_dvd hp h6
    omega
  let u := first n
  let v := second n
  have huv : u < v := comparison n
  obtain ⟨u4,v4,u9,v9⟩ := small_primes h6 hn
  change u % 4 = 1 at u4
  change v % 4 = 3 at v4
  change u % 9 = 2 at u9
  change v % 9 = 5 at v9
  have big (p : ℕ) (hp : p.Prime) (d : p ∣ 6*M) (hb : 3 < p) :
      u % p = 2 ∧ v % p = 3 := by
    have hle := Nat.le_of_dvd (by omega : 0 < 6*M) d
    obtain ⟨a,b⟩ := other_primes hp hb (Nat.dvd_factorial (by omega) (show p-1 ≤ 6*M+6 by omega))
    change u % p = 2 % p at a
    change v % p = 3 % p at b
    exact ⟨a.trans (Nat.mod_eq_of_lt (by omega)), b.trans (Nat.mod_eq_of_lt hb)⟩
  have gu := generated n (by omega)
  refine ⟨u,v,gu.1,gu.2,huv,?_,?_,?_,by omega,by omega⟩
  · apply Nat.coprime_of_dvd
    intro p hp d e
    have he := Nat.mod_eq_zero_of_dvd e
    by_cases hb : 3 < p
    · have := (big p hp d hb).1
      omega
    · have := hp.two_le
      interval_cases p <;> omega
  · apply Nat.coprime_of_dvd
    intro p hp d e
    have he := Nat.mod_eq_zero_of_dvd e
    by_cases hb : 3 < p
    · have := (big p hp d hb).2
      omega
    · have := hp.two_le
      interval_cases p <;> omega
  · have div6 : 6 ∣ v-u := by omega
    obtain ⟨d,hd⟩ := div6
    have hc : Nat.Coprime M d := by
      apply Nat.coprime_of_dvd
      intro p hp e f
      by_cases hb : 3 < p
      · obtain ⟨a,b⟩ := big p hp (dvd_mul_of_dvd_right e 6) hb
        have hsub : p ∣ v-u := hd ▸ dvd_mul_of_dvd_right f 6
        have heq := (Nat.modEq_iff_dvd' huv.le).mpr hsub
        change u % p = v % p at heq
        omega
      · have := hp.two_le
        interval_cases p <;> omega
    rw [hd,Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]

end Erdos424LocalUnitPair

#print axioms Erdos424LocalUnitPair.comparison
#print axioms Erdos424LocalUnitPair.chosen
