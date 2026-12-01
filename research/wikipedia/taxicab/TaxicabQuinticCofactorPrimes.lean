import TaxicabQuinticPairSum

/-! Prime divisors of the cyclotomic cofactor of a primitive sum of fifth powers. -/
namespace Taxicab.FifthPowerFactors

private theorem integer_formula (a b : ℕ) :
    (cofactor a b : ℤ) = (a:ℤ)^4-a^3*b+a^2*b^2-a*b^3+b^4 := by
  by_cases zero : a+b=0
  · obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
    decide
  have h : ((a:ℤ)+b)*(cofactor a b:ℤ)=(a:ℤ)^5+b^5 := by exact_mod_cast product_cofactor a b
  apply mul_left_cancel₀ (show (a:ℤ)+b ≠ 0 by omega)
  rw [h]
  ring

theorem cofactor_mod (p a b : ℕ) :
    (cofactor a b : ZMod p) = (a:ZMod p)^4-a^3*b+a^2*b^2-a*b^3+b^4 := by
  have h := congrArg (Int.castRingHom (ZMod p)) (integer_formula a b)
  simpa using h

theorem five_dvd_iff (a b : ℕ) : 5 ∣ cofactor a b ↔ 5 ∣ a+b := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have poly (x y : ZMod 5) : x^4-x^3*y+x^2*y^2-x*y^3+y^4=(x+y)^4 := by
    revert x y; decide +kernel
  rw [← ZMod.natCast_eq_zero_iff,cofactor_mod,poly,pow_eq_zero_iff (by decide : 4≠0),
    ← Nat.cast_add,ZMod.natCast_eq_zero_iff]

theorem five_dvd_value (a b : ℕ) : 5 ∣ a^5+b^5 ↔ 5 ∣ a+b := by
  rw [← product_cofactor,Nat.prime_five.dvd_mul,five_dvd_iff,or_self]

theorem not_twentyfive_dvd {a b : ℕ} (hc : a.Coprime b) : ¬ 25 ∣ cofactor a b := by
  have table : ∀ x y : ZMod 25, x^4-x^3*y+x^2*y^2-x*y^3+y^4=0 →
      x.val % 5=0 ∧ y.val % 5=0 := by decide +kernel
  intro bad
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr bad
  rw [cofactor_mod] at z
  have ⟨l,r⟩ := table _ _ z
  simp only [ZMod.val_natCast,Nat.mod_mod_of_dvd _ (by decide : 5∣25)] at l r
  have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero l) (Nat.dvd_of_mod_eq_zero r)
  rw [hc.gcd_eq_one] at d
  omega

theorem cofactor_prime {a b p : ℕ} (hc : a.Coprime b) (hp : p.Prime)
    (hdiv : p ∣ cofactor a b) (hne : p≠5) : ¬ p ∣ a+b ∧ 5 ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have eq : (a:ZMod p)^5+b^5=0 := by
    have d := hdiv.trans (Dvd.intro_left (a+b) (product_cofactor a b))
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr d
  have no : ¬ ((a:ZMod p)=0 ∧ (b:ZMod p)=0) := by
    rintro ⟨x,y⟩
    have d := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp x) ((ZMod.natCast_eq_zero_iff _ _).mp y)
    rw [hc.gcd_eq_one] at d
    exact hp.not_dvd_one d
  have na : (a:ZMod p)≠0 := by
    intro x
    rw [x,zero_pow (by decide : 5≠0),zero_add] at eq
    exact no ⟨x,(pow_eq_zero_iff (by decide : 5≠0)).mp eq⟩
  have nb : (b:ZMod p)≠0 := by
    intro x
    rw [x,zero_pow (by decide : 5≠0),add_zero] at eq
    exact no ⟨(pow_eq_zero_iff (by decide : 5≠0)).mp eq,x⟩
  have n5 : (5:ZMod p)≠0 := by
    change ((5:ℕ):ZMod p) ≠ 0
    exact fun k => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp ((ZMod.natCast_eq_zero_iff _ _).mp k))
  have ns : (a:ZMod p)+b ≠ 0 := by
    intro H
    have bv : (b:ZMod p) = -a := by linear_combination H
    rw [cofactor_mod,bv] at z
    have e : (5:ZMod p)*a^4=0 := by linear_combination z
    exact (mul_ne_zero n5 (pow_ne_zero _ na)) e
  refine ⟨fun h => ns (by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h),?_⟩
  let y : ZMod p := -(a:ZMod p)/b
  have y0 : y≠0 := div_ne_zero (neg_ne_zero.mpr na) nb
  have y1 : y≠1 := by
    intro h
    have h' := (div_eq_iff nb).mp h
    apply ns
    linear_combination -h'
  have power : y^5=1 := by
    dsimp [y]
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ nb)]
    linear_combination -eq
  have horder := orderOf_dvd_of_pow_eq_one power
  rcases (Nat.dvd_prime Nat.prime_five).mp horder with trivial | five
  · exact False.elim (y1 (orderOf_eq_one_iff.mp trivial))
  · rw [← five]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one y0)

#print axioms Taxicab.FifthPowerFactors.cofactor_mod
#print axioms Taxicab.FifthPowerFactors.five_dvd_iff
#print axioms Taxicab.FifthPowerFactors.five_dvd_value
#print axioms Taxicab.FifthPowerFactors.not_twentyfive_dvd
#print axioms Taxicab.FifthPowerFactors.cofactor_prime
end Taxicab.FifthPowerFactors
