import Green51TwoThreeProducts

/-! # a square-root-dimensional bound for every Frobenius exponent -/

open scoped Pointwise

namespace Green51FrobeniusCubicOrbit

theorem box_bound {m e d t : ℕ} (pos : 0 < m) (box : m < (t+1)*(t+1)) (hm : 2^m ≡ 1 [MOD d])
    (he : 2^e ≡ 3 [MOD d]) : d ≤ 6^t := by
  by_contra! large
  let f (p : Fin (t+1) × Fin (t+1)) : Fin m := ⟨(p.1.val+e*p.2.val)%m,Nat.mod_lt _ pos⟩
  have bound (p : Fin (t+1) × Fin (t+1)) : 2^p.1.val*3^p.2.val < d := by
    calc
      _ ≤ 2^t*3^t := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.1.isLt))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.2.isLt))
      _ = 6^t := (mul_pow 2 3 t).symm
      _ < _ := large
  have inj : Function.Injective f := by
    intro p q eq
    have exp : (p.1.val+e*p.2.val)%m=(q.1.val+e*q.2.val)%m := congrArg Fin.val eq
    have cp := product_residue hm he p.1.val p.2.val
    rw [exp] at cp
    have same := cp.trans (product_residue hm he q.1.val q.2.val).symm
    change _ % d= _ % d at same
    rw [Nat.mod_eq_of_lt (bound p),Nat.mod_eq_of_lt (bound q)] at same
    obtain ⟨h₁,h₂⟩ := products_injective same
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  have dims := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_prod,Fintype.card_fin] at dims
  omega

theorem exponent_gcd (m e : ℕ) (pos : 0 < m) (high : 2 ≤ e) :
    Nat.gcd (2^m-1) (2^e-3) ≤ 6^(Nat.sqrt m) := by
  let d := Nat.gcd (2^m-1) (2^e-3)
  have mone : 1 ≤ 2^m := Nat.one_le_two_pow
  have ethree : 3 ≤ 2^e := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) high)
  exact box_bound (e := e) pos (Nat.lt_succ_sqrt m)
    ((Nat.modEq_iff_dvd' mone).mpr (Nat.gcd_dvd_left _ _)).symm
    ((Nat.modEq_iff_dvd' ethree).mpr (Nat.gcd_dvd_right _ _)).symm

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.box_bound
#print axioms Green51FrobeniusCubicOrbit.exponent_gcd
