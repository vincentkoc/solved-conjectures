import CunninghamJonesOrderCuts

/-! Connectivity of the order graph forbids all splittings of the
coefficient primes, even when different edges use different divisors. -/
namespace CunninghamChain
open Polynomial SimpleGraph
open scoped Polynomial
abbrev JonesCoeffPrime (m : ℕ) := {p : ℕ // p.Prime ∧ p∣m}

def jonesOrderGraph (m j : ℕ) : SimpleGraph (JonesCoeffPrime m) where
  Adj p s := p≠s ∧ JonesOrderLink j p.val s.val
  symm := by
    constructor
    rintro p s ⟨ne,pj,sj,k,kj,h⟩
    exact ⟨ne.symm,sj,pj,k,kj,fun q qp qj => (h q qp qj).symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem walk_stays {V : Type*} {G : SimpleGraph V} (S : V→Prop)
    (step : ∀ {x y},G.Adj x y → S x → S y) {p q : V} (w : G.Walk p q) : S p → S q := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun x => ih (step h x)

/-- Within a connected component, a single prime divisor of the constant
of a monic factor forces every coefficient prime in that component to divide it. -/
theorem jones_component_constant_iff {m j : ℕ} (hj : 0<j) {A B : ℤ[X]}
    (ha : A.Monic) (hb : B.Monic) (hab : A*B=jonesSumPolynomial m j)
    {x y : JonesCoeffPrime m} (reach : (jonesOrderGraph m j).Reachable x y) :
    x.val∣(A.coeff 0).natAbs ↔ y.val∣(A.coeff 0).natAbs := by
  have step {v w : JonesCoeffPrime m} (adj : (jonesOrderGraph m j).Adj v w)
      (va : v.val∣(A.coeff 0).natAbs) : w.val∣(A.coeff 0).natAbs := by
    by_contra no
    have into : w.val∣(A.coeff 0).natAbs*(B.coeff 0).natAbs := by
      rw [jones_factor_constants_product hab];exact w.property.2
    exact jones_no_link_across_factors hj ha hb hab v.property.1 w.property.1 va
      ((w.property.1.dvd_mul.mp into).resolve_left no) adj.2
  obtain ⟨path⟩ := reach
  exact ⟨walk_stays (fun v : JonesCoeffPrime m => v.val∣(A.coeff 0).natAbs) step path,
    walk_stays (fun v : JonesCoeffPrime m => v.val∣(A.coeff 0).natAbs) step path.reverse⟩

theorem jones_irreducible_of_order_connectivity {m j : ℕ} (hm : 2 ≤ m) (hj : 0<j)
    (conn : (jonesOrderGraph m j).Preconnected) :
    Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) := by
  apply jones_irreducible_of_order_cuts hm hj
  intro u v hu hv prod co
  obtain ⟨p,pr,pu⟩ := Nat.exists_prime_and_dvd (by omega : u≠1)
  obtain ⟨s,sr,sv⟩ := Nat.exists_prime_and_dvd (by omega : v≠1)
  let x : JonesCoeffPrime m := ⟨p,pr,prod ▸ dvd_mul_of_dvd_left pu v⟩
  let y : JonesCoeffPrime m := ⟨s,sr,prod ▸ dvd_mul_of_dvd_right sv u⟩
  by_contra no
  have step {a b : JonesCoeffPrime m} (h : (jonesOrderGraph m j).Adj a b) (au : a.val∣u) : b.val∣u := by
    by_contra bu
    have into : b.val∣u*v := by rw [prod];exact b.property.2
    have bv := (b.property.1.dvd_mul.mp into).resolve_left bu
    exact no ⟨a.val,b.val,a.property.1,au,b.property.1,bv,h.2⟩
  obtain ⟨w⟩ := conn x y
  have su := walk_stays (fun a : JonesCoeffPrime m => a.val∣u) step w pu
  exact sr.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd su sv)

#print axioms jones_component_constant_iff
#print axioms jones_irreducible_of_order_connectivity
end CunninghamChain
