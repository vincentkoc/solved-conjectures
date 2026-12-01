import CunninghamJonesCyclicDegreeSplit
import CunninghamJonesCommonOrder
import CunninghamJonesFrobeniusDegrees

/-! The Frobenius and common-order certificates for the short initial parts of the
ternary and quinary progressions. -/
namespace CunninghamChain.CyclicJones
set_option maxRecDepth 24000
set_option exponentiation.threshold 1000

abbrev Good (j : ℕ) := Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))

private theorem inversion {j h : ℕ} (div : j∣19^h+1) (pos : 0<h) : Good j :=
  jones_nine_frobenius_degree div pos

private theorem deg_29 : Good 29 := inversion (h:=14) (by decide) (by decide)

private theorem deg_89 : Good 89 := inversion (h:=44) (by decide) (by decide)

private theorem deg_269 : Good 269 := inversion (h:=134) (by decide) (by decide)

private theorem deg_809 : Good 809 := inversion (h:=101) (by decide) (by decide)

private theorem deg_2429 : Good 2429 := inversion (h:=519) (by decide) (by decide)

private theorem deg_3749 : Good 3749 := inversion (h:=891) (by decide) (by decide)

private theorem coefficient_prime {p : ℕ} (prime : p.Prime) (d : p∣342) : p=2 ∨ p=3 ∨ p=19 := by
  rw [show 342=2*(3*(3*19)) by decide] at d
  simpa only [prime.dvd_mul,Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 19),or_self_left] using d

private theorem deg_149 : Good 149 := by
  apply jones_irreducible_of_common_order (m:=342) (j:=149) (k:=37) (by decide) (by decide) (by decide) (by decide)
  intro p pp pm q qp qj
  have eq := (Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 149)).mp qj
  subst q
  apply order_prime_factor _ (e:=4) (by decide : Nat.Prime 37) <;>
    rcases coefficient_prime pp pm with rfl|rfl|rfl <;> decide

private theorem deg_7289 : Good 7289 := by
  apply jones_irreducible_of_common_order (m:=342) (j:=7289) (k:=2) (by decide) (by decide) (by decide) (by decide)
  intro p pp pm q qp qj
  have qs : q=37 ∨ q=197 := by
    rw [show 7289=37*197 by decide,qp.dvd_mul] at qj
    simpa only [Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 37),
      Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 197)] using qj
  rcases coefficient_prime pp pm with rfl|rfl|rfl <;> rcases qs with rfl|rfl
  · exact order_prime_factor _ (e:=18) (by decide : Nat.Prime 2) (by decide) (by decide)
  · exact order_prime_factor _ (e:=98) (by decide : Nat.Prime 2) (by decide) (by decide)
  · exact order_prime_factor _ (e:=9) (by decide : Nat.Prime 2) (by decide) (by decide)
  · exact order_prime_factor _ (e:=98) (by decide : Nat.Prime 2) (by decide) (by decide)
  · exact order_prime_factor _ (e:=18) (by decide : Nat.Prime 2) (by decide) (by decide)
  · exact order_prime_factor _ (e:=7) (by decide : Nat.Prime 2) (by decide) (by decide)

theorem ternary_initial {a : ℕ} (ha : a≤5) : Good (30*3^a-1) := by
  interval_cases a
  · exact deg_29
  · exact deg_89
  · exact deg_269
  · exact deg_809
  · exact deg_2429
  · exact deg_7289

theorem quinary_initial {a : ℕ} (ha : a≤3) (ne : a≠2) : Good (30*5^a-1) := by
  interval_cases a
  · exact deg_29
  · exact deg_149
  · exact False.elim (ne rfl)
  · exact deg_3749

#print axioms ternary_initial
#print axioms quinary_initial
end CunninghamChain.CyclicJones
