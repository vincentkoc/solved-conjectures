import BetrothedCommonPrimeObstruction

/-! Paired prime obstructions in the square root of a same-parity endpoint. -/
namespace BetrothedNumbers.ParitySieve

open scoped ArithmeticFunction.sigma

theorem cubic_class (p : ℕ) (prime : p.Prime) (residue : p%3=1) :
    ∃ r : ZMod p, IsUnit r ∧ r^2+r+1=0 := by
  let : Fact p.Prime := ⟨prime⟩
  have div : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime prime]
    omega
  obtain ⟨u,order⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 div
  have pow : u^3=1 := order ▸ pow_orderOf_eq_one u
  have hr : (u : ZMod p)^3=1 := by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) pow
  have ne : (u : ZMod p) ≠ 1 := by
    intro h
    have one : u=1 := Units.ext h
    simp [one] at order
  refine ⟨u,u.isUnit,?_⟩
  apply (mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1)=0 by linear_combination hr)).resolve_left
  exact sub_ne_zero.mpr ne

theorem square_factor_hit {p q a d : ℕ} (qp : q.Prime) (large : 2 < q)
    (hd : d=1 ∨ d=2) (simple : q∣a ∧ ¬ q^2∣a)
    (root : (q : ZMod p)^2+q+1=0) : p ∣ σ 1 (d*a^2) := by
  obtain ⟨⟨b,eq⟩,square⟩ := simple
  have copB : q.Coprime b := qp.coprime_iff_not_dvd.mpr (by
    rintro ⟨t,ht⟩
    exact square ⟨t,by rw [eq,ht]; ring⟩)
  have copD : q.Coprime d := by
    rcases hd with rfl|rfl
    · simp
    · exact (Nat.coprime_primes qp Nat.prime_two).mpr (by omega)
  have cop : (q^2).Coprime (d*b^2) := (copD.mul_right (copB.pow_right 2)).pow_left 2
  have factor : d*a^2=q^2*(d*b^2) := by rw [eq]; ring
  rw [factor,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop]
  apply dvd_mul_of_dvd_left
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [ArithmeticFunction.sigma_one_apply_prime_pow qp]
  simpa [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using root

theorem incompatible_factors {m n p q a d : ℕ} (pair : IsBetrothed m n)
    (par : Even m ↔ Even n) (shape : m=d*a^2) (hd : d=1 ∨ d=2)
    (prime : p.Prime) (classP : p%8=7) (first : p∣a) (qp : q.Prime)
    (large : 2 < q) (root : (q : ZMod p)^2+q+1=0) (second : q∣a) :
    q^2∣a := by
  by_contra h
  have hit := square_factor_hit qp large hd ⟨second,h⟩ root
  have divides : p∣m := by
    rw [shape,pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left first _) _
  exact excluded_common_prime pair par prime classP divides (shape ▸ hit)

#print axioms BetrothedNumbers.ParitySieve.cubic_class
#print axioms BetrothedNumbers.ParitySieve.square_factor_hit
#print axioms BetrothedNumbers.ParitySieve.incompatible_factors

end BetrothedNumbers.ParitySieve
