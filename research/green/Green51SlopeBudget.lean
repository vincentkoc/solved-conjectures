import Green51SlopeSecondMoment

/-! # Scalar bounds for successive field-slope lifts -/

namespace Green51SlopeFibres

/-- Each new exceptional row fits in the reserve of one old target. -/
theorem reserve {k q d e : ℕ} (kq : k≤q) (hq : 1≤q)
    (step : e ≤ q^2*d + k*(q-1)) : e+1≤q^2*(d+1) := by
  have s := Nat.mul_le_mul_right (q-1) kq
  have h : q*(q-1)+q=q^2 := by
    rw [←Nat.mul_succ,show (q-1).succ=q by omega,pow_two]
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Normalized squared excess gains between one half and two at each level. -/
theorem energy_step {k q L e : ℕ} (hk : 2≤k) (kq : k≤q) (qk : q≤2*k)
    (lo : k^2*L≤2*e) (hi : e≤2*k^2*L) :
    (k*q)^2*(L+1)≤2*(q^2*e+q^2*k*(q-1)) ∧
      q^2*e+q^2*k*(q-1)≤2*(k*q)^2*(L+1) := by
  have lm : k≤2*(q-1) := by omega
  have hm : q-1≤2*k := by omega
  have a := Nat.mul_le_mul_left (q^2) lo
  have b := Nat.mul_le_mul_left (q^2*k) lm
  have c := Nat.mul_le_mul_left (q^2) hi
  have d := Nat.mul_le_mul_left (q^2*k) hm
  constructor <;> nlinarith only [a,b,c,d]

end Green51SlopeFibres
#print axioms Green51SlopeFibres.reserve
#print axioms Green51SlopeFibres.energy_step
