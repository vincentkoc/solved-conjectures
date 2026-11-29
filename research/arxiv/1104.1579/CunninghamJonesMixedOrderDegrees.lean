import CunninghamJonesOrderConnectivity
import CunninghamJonesMixedOrderData

/-! Mixed-prime Jones degrees with two different order divisors on
the coefficient primes 2, 3, and 19. -/
namespace CunninghamChain.JonesMixedOrders
open Polynomial SimpleGraph
open scoped Polynomial

theorem mixed_degree_irreducible {m j : ℕ} (hm : 2 ≤ m) (hj : 0<j) (even : 2∣m)
    (coeffPrimes : ∀ p : ℕ,p.Prime → p∣m → p=2 ∨ p=3 ∨ p=19)
    (degreePrimes : ∀ q : ℕ,q.Prime → q∣j → q∣pool) :
    Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) := by
  have miss {p : ℕ} (pp : p.Prime) (no : ¬p∣pool) : ¬p∣j := fun h => no (degreePrimes p pp h)
  have h2 := miss Nat.prime_two (by decide)
  have h3 := miss Nat.prime_three (by decide)
  have h19 := miss (by decide : Nat.Prime 19) (by decide)
  have h13 := miss (by decide : Nat.Prime 13) (by decide)
  let two : JonesCoeffPrime m := ⟨2,Nat.prime_two,even⟩
  have reach (a : JonesCoeffPrime m) : (jonesOrderGraph m j).Reachable two a := by
    by_cases eq : two=a
    · exact eq ▸ SimpleGraph.Reachable.rfl
    have other := (coeffPrimes a.val a.property.1 a.property.2).resolve_left
      (fun h => eq (Subtype.ext h.symm))
    have edge : (jonesOrderGraph m j).Adj two a := by
      refine ⟨eq,?_⟩
      change JonesOrderLink j 2 a.val
      rcases other with h|h
      · rw [h]
        exact ⟨h2,h3,2,h2,fun q qp qj => (pool_orders qp (degreePrimes q qp qj)).1⟩
      · rw [h]
        exact ⟨h2,h19,13,h13,fun q qp qj => (pool_orders qp (degreePrimes q qp qj)).2⟩
    exact edge.reachable
  exact jones_irreducible_of_order_connectivity hm hj (fun x y => (reach x).symm.trans (reach y))

theorem fourth_mixed_degrees {n j : ℕ} (dj : j∣pool^n) :
    Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ)) := by
  apply mixed_degree_irreducible (by decide) (Nat.pos_of_dvd_of_pos dj (pow_pos (by decide : 0<pool) n)) (by decide)
  · intro p pp dv
    rw [show 342=2*(3*(3*19)) by decide] at dv
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq pp Nat.prime_three,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 19)] at dv
    tauto
  · exact fun _ qp qj => qp.dvd_of_dvd_pow (qj.trans dj)

#print axioms mixed_degree_irreducible
#print axioms fourth_mixed_degrees
end CunninghamChain.JonesMixedOrders
