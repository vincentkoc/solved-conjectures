import CunninghamPrivateFactorDeterminants

/-! A large divisor at a positive site belongs to no other selected site
of either Cunningham recurrence from the same seed. -/
namespace CunninghamChain.PrivateFactors

private theorem second_pos {p : ℕ} (hp : 0<p) (j : ℕ) : 0<secondKindTerm p j := by
  induction j with
  | zero => exact hp
  | succ j ih => simp only [secondKindTerm]; omega

theorem term_affine (b : Bool) {p : ℕ} (hp : 0<p) (j : ℕ) :
    ((if b then firstKindTerm p j else secondKindTerm p j : ℕ) : ℤ) =
      (2:ℤ)^j*p+intercept b (2^j) := by
  cases b
  · simp only [Bool.false_eq_true,if_false,intercept]
    induction j with
    | zero => simp [secondKindTerm]
    | succ j ih =>
      rw [secondKindTerm, Nat.cast_sub (by have := second_pos hp j;omega)]
      push_cast
      rw [ih,pow_succ]
      ring
  · simp only [if_true,intercept]
    induction j with
    | zero => simp [firstKindTerm]
    | succ j ih =>
      simp only [firstKindTerm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ih,pow_succ]
      ring

theorem private_divisor {p q H i j : ℕ} (hp : 0<p) (b c : Bool)
    (ip : 0 < i) (jp : 0 < j) (ih : i ≤ H) (jh : j ≤ H) (different : b = c → i ≠ j)
    (large : 2*(2^H)^2 < q)
    (hit : q∣(if b then firstKindTerm p i else secondKindTerm p i)) :
    ¬q∣(if c then firstKindTerm p j else secondKindTerm p j) := by
  intro other
  have hb := Int.natCast_dvd_natCast.mpr hit
  have hc := Int.natCast_dvd_natCast.mpr other
  rw [term_affine b hp i] at hb
  rw [term_affine c hp j] at hc
  have div := common_dvd_determinant b c _ _ _ _ hb hc
  have ai : 1 < (2:ℤ)^i := one_lt_pow₀ (by decide) ip.ne'
  have aj : 1 < (2:ℤ)^j := one_lt_pow₀ (by decide) jp.ne'
  have neq := determinant_ne b c ai aj (fun bc eq => different bc
    ((pow_right_injective₀ (by decide : 0 < (2:ℤ)) (by decide : (2:ℤ)≠1)) eq))
  have lb := Int.le_of_dvd (abs_pos.mpr neq) ((dvd_abs _ _).mpr div)
  have ub := determinant_abs b c ai.le aj.le
  have lim : 2*(2:ℤ)^i*2^j≤2*(2^H)^2 := by
    rw [sq, mul_assoc]
    gcongr <;> norm_num
  have small : (2:ℤ)*(2^H)^2 < q := by exact_mod_cast large
  omega

#print axioms term_affine
#print axioms private_divisor
end CunninghamChain.PrivateFactors
