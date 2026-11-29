import CunninghamJonesSmoothNeighbors
import CunninghamJonesConsecutiveConstants
import CunninghamJonesSmoothDensity

/-! Uniform irreducibility in rough degrees for every smooth coefficient. -/
namespace CunninghamChain.JonesRoughDegrees
open Polynomial Finset SmoothNeighbors
noncomputable section

/-- A reduced Jones degree has no prime factor at most the coefficient cutoff. -/
def rough (B j : ℕ) := ∀ p : ℕ, p.Prime → p∣j → B<p

private theorem totient_smooth {B m p : ℕ} (sm : m ∈ jonesSmoothCoefficients B)
    (prime : p.Prime) (dvd : p∣m.totient) : p≤B := by
  have prod : p ∣ m * ∏ q ∈ m.primeFactors, (q-1) := by
    rw [←Nat.totient_mul_prod_primeFactors]
    exact dvd_mul_of_dvd_left dvd _
  rcases prime.dvd_mul.mp prod with hm|hq
  · exact sm.2 _ prime hm
  · obtain ⟨q,member,div⟩ := (Nat.prime_iff.mp prime).dvd_finsetProd_iff _ |>.mp hq
    have pr := Nat.prime_of_mem_primeFactors member
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) div).trans
      ((Nat.sub_le q 1).trans (sm.2 q pr (Nat.dvd_of_mem_primeFactors member)))

theorem rough_coprime_totient {B m j : ℕ} (sm : m ∈ jonesSmoothCoefficients B) (hj : rough B j) :
    j.Coprime m.totient :=
  Nat.coprime_of_dvd fun p prime dp dv => (hj p prime dp).not_ge (totient_smooth sm prime dv)

/-- With degree coprime to the coefficient totient, every exceptional pair lies
in one bounded rectangle. Both its coefficient and its degree may vary. -/
theorem bounded_exceptions_of_valuation (valuation : PellValuationBound) (B : ℕ) :
    ∃ M J : ℕ, ∀ m ∈ jonesSmoothCoefficients B, ∀ j : ℕ, 0<j → j.Coprime m.totient →
      ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) → m≤M ∧ j<J := by
  obtain ⟨K,H⟩ := bounded_neighbors_of_valuation valuation B
  let M := max 2 (K*(K+1))
  let J := 4^(4+M^2+M^2)
  refine ⟨M,J,?_⟩
  intro m sm j hj cop red
  have hm : 2 ≤ m := sm.1
  have mb : m≤M := by
    by_cases h : 3 ≤ m
    · obtain ⟨u,_,eq⟩ := consecutive_of_reducible h hj cop red
      have bound := H u (fun p prime dv => sm.2 p prime (eq ▸ dv))
      exact eq ▸ (Nat.mul_le_mul bound (Nat.succ_le_succ bound)).trans (le_max_right ..)
    · exact (by omega : m≤2).trans (le_max_left ..)
  refine ⟨mb,?_⟩
  by_contra! large
  apply red (jones_irreducible_of_large_degree m j hm ?_)
  have e : 4+(m-1)^2+m^2 ≤ 4+M^2+M^2 := by
    gcongr
    exact (Nat.sub_le m 1).trans mb
  exact Nat.lt_succ_of_le ((Nat.pow_le_pow_right (by decide : 0<4) e).trans large)

/-- Uniformity includes each positive power of every sufficiently large prime base. -/
theorem prime_powers_of_valuation (valuation : PellValuationBound) (B : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, q.Prime → ∀ m ∈ jonesSmoothCoefficients B, ∀ e : ℕ,
      Irreducible ((jonesSumPolynomial m (q^e)).map (Int.castRingHom ℚ)) := by
  obtain ⟨_,J,H⟩ := bounded_exceptions_of_valuation valuation B
  refine ⟨max (B+1) J,?_⟩
  intro q hq pr m sm e
  by_cases zero : e=0
  · rw [zero,pow_zero]
    apply irreducible_of_degree_eq_one
    have ⟨deg,mon⟩ := jonesSumPolynomial_shape m 1
    rw [degree_eq_natDegree ((mon (by decide)).map _).ne_zero,(mon (by decide)).natDegree_map,deg]
    rfl
  · have qr : rough B (q^e) := by
      intro p pp div
      have eq := (Nat.prime_dvd_prime_iff_eq pp pr).mp (pp.dvd_of_dvd_pow div)
      omega
    have size : J ≤ q^e := (le_max_right (B+1) J).trans
      (hq.trans (by simpa only [pow_one] using Nat.pow_le_pow_right pr.pos (show 1≤e by omega)))
    by_contra red
    exact size.not_gt (H m sm _ (Nat.pow_pos pr.pos) (rough_coprime_totient sm qr) red).2

#print axioms rough_coprime_totient
#print axioms bounded_exceptions_of_valuation
#print axioms prime_powers_of_valuation
end
end CunninghamChain.JonesRoughDegrees
