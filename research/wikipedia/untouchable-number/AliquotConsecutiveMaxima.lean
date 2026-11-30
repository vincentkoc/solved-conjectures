import AliquotQuadraticEdge

/-! Exact maxima for rows centered between consecutive odd primes. -/
namespace UntouchableNumber.InverseEdge

theorem consecutive_max {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p < q)
    (next : ∀ r : ℕ, r.Prime → p < r → q ≤ r) (big : 64 ≤ p) :
    IsGreatest {n : ℕ | aliquot n=p+q+1} (p*q) := by
  refine ⟨prime_product_sum hp hq order.ne,?_⟩
  intro n mem
  change aliquot n = p+q+1 at mem
  by_contra! larger
  obtain ⟨r,hr,pr,r2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have q2 := (next r hr pr).trans r2
  have size : p+q+1 ≤ 4*p := by omega
  have bound : (p+q+1)^3 ≤ (p*q)^2 := calc
    _ ≤ (4*p)^3 := Nat.pow_le_pow_left size 3
    _ = 64*p^3 := by ring
    _ ≤ p*p^3 := Nat.mul_le_mul_right _ big
    _ = (p*p)^2 := by ring
    _ ≤ (p*q)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left p order.le) 2
  have hi := bound.trans_lt (Nat.pow_lt_pow_left larger (by decide : 2≠0))
  obtain ⟨i,pi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j,qj⟩ := hq.odd_of_ne_two (by omega)
  have odd : Odd (p+q+1) := ⟨i+j+1,by omega⟩
  obtain ⟨x,y,hx,_,xy,prod,sum⟩ := large_preimage (by omega) odd mem hi
  have xp : x ≤ p := by
    by_contra! h
    have := next x hx h
    omega
  obtain ⟨u,pu⟩ := Nat.exists_eq_add_of_le xp
  have yu : y=q+u := by omega
  have ord : x ≤ q := by omega
  have gap := Nat.mul_le_mul_right u ord
  rw [prod,pu,yu] at larger
  nlinarith

theorem arbitrarily_large_maxima (B : ℕ) :
    ∃ p q : ℕ, B < p ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ 2*p ∧ Odd (p+q+1) ∧
      IsGreatest {n : ℕ | aliquot n=p+q+1} (p*q) := by
  obtain ⟨p,lo,hp⟩ := Nat.exists_infinite_primes (max (B+1) 64)
  obtain ⟨r,hr,pr,r2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have ex : ∃ q : ℕ, q.Prime ∧ p < q := ⟨r,hr,pr⟩
  let q := Nat.find ex
  have props : q.Prime ∧ p < q := Nat.find_spec ex
  have next : ∀ s : ℕ, s.Prime → p < s → q ≤ s :=
    fun _ hs ps => Nat.find_min' ex ⟨hs,ps⟩
  have big := (le_max_right (B+1) 64).trans lo
  have bp := (le_max_left (B+1) 64).trans lo
  refine ⟨p,q,by omega,hp,props.1,props.2,(next r hr pr).trans r2,?_,
    consecutive_max hp props.1 props.2 next big⟩
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := props.1.odd_of_ne_two (by omega)
  exact ⟨a+b+1,by omega⟩

#print axioms UntouchableNumber.InverseEdge.consecutive_max
#print axioms UntouchableNumber.InverseEdge.arbitrarily_large_maxima

end UntouchableNumber.InverseEdge
