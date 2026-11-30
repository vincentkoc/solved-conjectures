import SierpinskiCharacterLoss

/-! # Relating shifted-prime divisors to the actual first-denominator count -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset

def hits (S : Finset ℕ) (p t : ℕ) : Finset ℕ := S.filter fun q ↦ q ∣ p+t

theorem hits_subset {S : Finset ℕ} (pr : ∀ q ∈ S, q.Prime ∧ q ≠ 5) {p : ℕ} (hp : p.Prime) :
    hits S p (remainder p) ⊆ (p*first p).primeFactors := by
  intro q hq
  obtain ⟨qs,dv⟩ := mem_filter.mp hq
  obtain ⟨qp,away⟩ := pr q qs
  rw [←first_residue] at dv
  have dn : ¬ q ∣ 5 := fun h ↦ (Nat.prime_dvd_prime_iff_eq qp (by decide)).mp h |> away
  have dx := (qp.dvd_mul.mp dv).resolve_left dn
  exact Nat.mem_primeFactors.mpr ⟨qp,dvd_mul_of_dvd_right dx _,by
    exact Nat.mul_ne_zero hp.ne_zero (by unfold first;omega)⟩

/-- A lower bound for a full sample of hits and one residue-three hit give many actual pairs. -/
theorem multiplicity_of_hits {S U : Finset ℕ} {p : ℕ} (hp : p.Prime) (large : 5 < p)
    (pr : ∀ q ∈ S, q.Prime ∧ q ≠ 5) (neg : ∀ q ∈ U, q.Prime ∧ q%4=3)
    (hit : remainder p=4 → (hits U p 4).Nonempty) :
    3^(hits S p (remainder p)).card ≤ 6*(tails p (first p)).ncard := by
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (card_le_card (hits_subset pr hp)))
  apply six_times_count hp large
  intro eq
  obtain ⟨q,occur⟩ := hit eq
  have inSet := (mem_filter.mp occur).1
  obtain ⟨qp,mark⟩ := neg q inSet
  have all (a : ℕ) (ha : a ∈ U) : a.Prime ∧ a ≠ 5 := by
    obtain ⟨pa,ha⟩ := neg a ha
    exact ⟨pa,by omega⟩
  exact ⟨q,hits_subset all hp (eq.symm ▸ occur),by omega⟩

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.hits_subset
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.multiplicity_of_hits
