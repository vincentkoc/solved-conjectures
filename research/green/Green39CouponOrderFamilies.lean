import Green39IsolatedQuotientOrders

/-! # Isolated subgroup orders for two cyclic prime-factor families -/

open Green39IsolatedQuotientOrders

namespace Green39CouponOrderFamilies

theorem semiprime {q p k R : ℕ} (qp : q.Prime) (pp : p.Prime) (small : q < k) (endcap : R*p < q*p) :
    isolated (q*p) k p R := by
  intro h div large cap
  obtain ⟨a,b,aq,bp,e⟩ := exists_dvd_and_dvd_of_dvd_mul div
  have qpos := qp.pos
  subst h
  rcases (Nat.dvd_prime qp).mp aq with rfl|rfl <;> rcases (Nat.dvd_prime pp).mp bp with rfl|rfl <;>
    try simp only [Nat.one_mul,Nat.mul_one] at *
  all_goals omega

theorem square_times_prime {q l k R : ℕ} (qp : q.Prime) (lp : l.Prime) (leq : l ≤ q)
    (small : q < k) (endcap : R*(q*l) < q*q) : isolated (q*(q*l)) k (q*l) R := by
  intro h div large cap
  have decomp : h ∣ q^2*l := by simpa only [pow_two,Nat.mul_assoc] using div
  obtain ⟨a,b,aq,bl,e⟩ := exists_dvd_and_dvd_of_dvd_mul decomp
  obtain ⟨j,jl,ej⟩ := (Nat.dvd_prime_pow qp).mp aq
  have nonzero := qp.pos
  have growth := Nat.mul_le_mul_left (q*q) (show 1 ≤ l from lp.pos)
  subst h
  rcases (Nat.dvd_prime lp).mp bl with one|prime <;> subst b <;> subst a <;> interval_cases j <;>
    simp only [pow_zero,pow_one,pow_two,Nat.one_mul,Nat.mul_one] at * <;> omega

#print axioms semiprime
#print axioms square_times_prime

end Green39CouponOrderFamilies
