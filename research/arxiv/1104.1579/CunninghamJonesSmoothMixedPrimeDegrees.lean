import CunninghamJonesFourthInitialRays

/-! The prime degrees among the thirteen remaining mixed exponents. -/

namespace CunninghamChain.CyclicJones.SmoothFold
set_option maxRecDepth 30000
set_option exponentiation.threshold 6000

private theorem coefficient_prime {p : ℕ} (hp : p.Prime) (dv : p∣342) :
    p=2 ∨ p=3 ∨ p=19 := by
  rw [show 342=2*(3*(3*19)) by decide] at dv
  simpa only [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19),or_self_left] using dv

private theorem prime_case {j k e : ℕ} (jp : j.Prime) (kp : k.Prime) (cop : Nat.Coprime 342 j) (no : ¬k∣j)
    (proof : ∀ p ∈ ([2,3,19]:List ℕ), (p:ZMod j)^(k*e)=1 ∧ (p:ZMod j)^e≠1) : Good j := by
  apply jones_irreducible_of_common_order (k:=k) (by decide) jp.pos cop no
  intro p hp dv q hq d
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq jp).mp d
  have pm : p∈([2,3,19]:List ℕ) := by rcases coefficient_prime hp dv with rfl|rfl|rfl <;> decide
  exact order_prime_factor _ kp (proof p pm).1 (proof p pm).2

theorem prime_179 : Good 179 := prime_case (k:=89) (e:=2)
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem prime_599 : Good 599 := prime_case (k:=13) (e:=46)
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem prime_1439 : Good 1439 := prime_case (k:=719) (e:=2)
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem prime_2879 : Good 2879 := prime_case (k:=1439) (e:=2)
  (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem prime_359 : Good 359 := jones_nine_frobenius_degree (h:=179) (by decide +kernel) (by decide)

theorem prime_719 : Good 719 := jones_nine_frobenius_degree (h:=359) (by decide +kernel) (by decide)

theorem prime_2399 : Good 2399 := jones_nine_frobenius_degree (h:=1199) (by decide +kernel) (by decide)

theorem prime_4799 : Good 4799 := jones_nine_frobenius_degree (h:=2399) (by decide +kernel) (by decide)

theorem prime_11519 : Good 11519 := jones_nine_frobenius_degree (h:=5759) (by decide +kernel) (by decide)

#print axioms prime_179
#print axioms prime_359
#print axioms prime_599
#print axioms prime_719
#print axioms prime_1439
#print axioms prime_2399
#print axioms prime_2879
#print axioms prime_4799
#print axioms prime_11519
end CunninghamChain.CyclicJones.SmoothFold
