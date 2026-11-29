import Green51DenseIrregularUpper
import Green51DenseIrregularLower

/-! # Finite exponential bounds for rows with a second root at half size -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Finset
open scoped Classical Pointwise

theorem decay_certificate (q : ℕ) (hq : 128≤ q) :
    2*(8+16*q)*56^q≤64^q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have scale : 2*(8+16*(n+1))*56≤2*(8+16*n)*64 := by omega
    calc
      2*(8+16*(n+1))*56^(n+1) = (2*(8+16*(n+1))*56)*56^n := by rw [pow_succ]; ring
      _ ≤ (2*(8+16*n)*64)*56^n := Nat.mul_le_mul_right _ scale
      _ = (2*(8+16*n)*56^n)*64 := by ring
      _ ≤ 64^(n+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem half_lower (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
    {q : ℕ} (hq : 128≤ q) (ord : Fintype.card W=2*q) :
    8^(2*q)≤2*(irregularRows (W×Tri) (4*(2*q))).card := by
  have bound := dense_lower W (by omega)
  dsimp only at bound
  rw [ord,Nat.mul_div_cancel_left q (by decide : 0<2)] at bound
  have seven : (7:ℕ)^(2*q)≤56^q := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) q
  have cert := decay_certificate q hq
  rw [pow_mul,show (8:ℕ)^2=64 by decide] at bound ⊢
  nlinarith only [bound,cert,Nat.mul_le_mul_left 8 seven]

theorem power_upper {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {m j : ℕ} (pos : 0< m) (ord : Fintype.card V=8*m) (pow : 4*m=2^j) :
    (irregularRows V (4*m)).card≤(8*m)^((4*m).sqrt+5)*8^m := by
  have e := dense_upper pos ord pow
  dsimp only at e
  rw [ord] at e
  have s : (4*m).sqrt+1≤8*m := by have := Nat.sqrt_le_self (4*m); omega
  have t : m/2+2≤8*m := by omega
  apply e.trans
  have b := Nat.mul_le_mul (Nat.mul_le_mul_right ((8*m)^((4*m).sqrt+3)) s) t
  apply Nat.mul_le_mul_right (8^m) (b.trans_eq ?_)
  rw [show (4*m).sqrt+5=((4*m).sqrt+3)+2 by omega,pow_add]
  ring

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.decay_certificate
#print axioms Green51ExceptionalRoots.half_lower
#print axioms Green51ExceptionalRoots.power_upper
