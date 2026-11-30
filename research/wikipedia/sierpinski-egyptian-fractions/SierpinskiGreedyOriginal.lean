import SierpinskiCharacterLoss

/-! # Sorted triples for the pinned Sierpiński predicate -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst

theorem first_lt_next {p : ℕ} (hp : p.Prime) (large : 5 < p) {v : ℕ × ℕ}
    (h : v ∈ tails p (first p)) : first p < v.1 := by
  have hx : 0 < first p := by unfold first;omega
  obtain ⟨hy,hz,_,eq⟩ := h
  obtain ⟨low,hi,_⟩ := prime_remainder hp large
  have residual := (completion_equation hp.pos hx hy hz (first_residue p)).mp eq
  obtain ⟨d,e,_,ay,_⟩ := (square_parameters (Nat.mul_pos hp.pos hx) low hy hz).mp residual
  have lo := Nat.mul_lt_mul_of_pos_right (show remainder p < p by omega) hx
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le lo (ay ▸ Nat.le_add_right _ _))

theorem original_of_tail {p : ℕ} {v : ℕ × ℕ} (h : v ∈ tails p (first p)) : HasSierpinskiDecomposition p := by
  obtain ⟨hy,hz,_,eq⟩ := h
  exact ⟨first p,v.1,v.2,by unfold first;omega,hy,hz,eq⟩

/-- The least permitted first denominator can fail even for a decomposable prime. -/
theorem prime_sixty_one : (tails 61 (first 61)).ncard=0 ∧ HasSierpinskiDecomposition 61 := by
  constructor
  · have h := three_four_count (n:=61) (x:=13) (t:=4) (by decide) (by decide)
      (by decide) (Or.inr rfl) (by decide) (by decide)
    change (4:ℤ)*(tails 61 13).ncard=((61*13:ℕ)^2).divisors.card+(-1:ℤ)*bias (61*13) 4 at h
    rw [square_divisors (A:=61*13) (by decide),Nat.cast_prod] at h
    have e : (∏ q ∈ (61*13:ℕ).primeFactors, ((2*(61*13:ℕ).factorization q+1:ℕ):ℤ))=
        bias (61*13) 4 := by
      apply Finset.prod_congr rfl
      intro q hq
      have pq := Nat.prime_of_mem_primeFactors hq
      obtain a|a := pq.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq)
      · have eq := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 61)).mp a
        simp [eq]
      · have eq := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 13)).mp a
        simp [eq]
    rw [e] at h
    change (tails 61 13).ncard=0
    omega
  · exact ⟨14,95,81130,by decide,by decide,by decide,by norm_num⟩

theorem original_type :
    (type_of% @SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) =
      (∀ {p : ℕ}, 2 ≤ p → HasSierpinskiDecomposition p) := rfl

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.first_lt_next
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.original_of_tail
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.prime_sixty_one
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.original_type
