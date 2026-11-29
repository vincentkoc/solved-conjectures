import CunninghamJonesFirstTraceRange

/-! The first trace range at parameter 43. The Lucas certificate for the odd
part follows the earlier Jones factor trace calculation. -/
namespace CunninghamChain
open Polynomial

private theorem odd_part_prime : Nat.Prime 2932031007403 := by
  apply lucas_primality _ 3 (by reduce_mod_char)
  intro q hq hd
  change q∣2*3*7*7*43*127*337*5419 at hd
  simp only [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3),Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 43),Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 127),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 337),Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 5419)] at hd
  rcases hd with (((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) <;> reduce_mod_char <;> decide

theorem jones_forty_three_first_trace_range {j : ℕ} (hj : 0<j) (bound : j≤86006242883805) :
    Irreducible ((jonesSumPolynomial (jonesConstant 43) j).map (Int.castRingHom ℚ)) ↔ j≠43 := by
  apply jones_prime_power_first_trace_range (by decide) (by decide) odd_part_prime.isPrimePow hj
  change 3*(j+1)<258018728651420
  omega

#print axioms jones_forty_three_first_trace_range
end CunninghamChain
