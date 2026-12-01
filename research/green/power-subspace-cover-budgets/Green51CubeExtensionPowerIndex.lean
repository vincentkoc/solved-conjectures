import Green51TwoThreeProducts

/-! # a cubic subfield whose units lie in an explicit index-6553 subgroup -/

open scoped Pointwise

namespace Green51PowerSubspaceCovers

theorem cubic_extension_index (j : ℕ) :
    6553 ∣ (2^(39*(6*j+1)))^2 + 2^(39*(6*j+1)) + 1 := by
  have period : 2^234 ≡ 1 [MOD 6553] := by decide
  have step : 2^(39*(6*j+1)) ≡ 2^39 [MOD 6553] := by
    rw [show 39*(6*j+1)=234*j+39 by omega,pow_add,pow_mul]
    calc (2^234)^j*2^39 ≡ (1:ℕ)^j*2^39 [MOD 6553] := Nat.ModEq.mul_right _ (Nat.ModEq.pow j period)
         _ ≡ 2^39 [MOD 6553] := by rw [one_pow,one_mul]
  apply Nat.modEq_zero_iff_dvd.mp
  exact (((step.pow 2).add step).add_right 1).trans (by decide)

theorem power_index : 6553 ∣ 2^15-3 := by decide

theorem smaller_field_order (j : ℕ) :
    (2^(39*(6*j+1))-1)*6553 ∣ 2^(117*(6*j+1))-1 := by
  let q := 2^(39*(6*j+1))
  have pos : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
  obtain ⟨s,hs⟩ := cubic_extension_index j
  refine ⟨s,?_⟩
  change 2^(117*(6*j+1))-1=(q-1)*6553*s
  rw [show 117*(6*j+1)=(39*(6*j+1))*3 by omega,pow_mul]
  change q^3-1=(q-1)*6553*s
  rw [mul_assoc,←hs]
  change q^3-1=(q-1)*(q^2+q+1)
  have cube : 1 ≤ q^3 := Nat.one_le_pow _ _ (by omega)
  zify [pos,cube]
  ring

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.cubic_extension_index
#print axioms Green51PowerSubspaceCovers.power_index
#print axioms Green51PowerSubspaceCovers.smaller_field_order
