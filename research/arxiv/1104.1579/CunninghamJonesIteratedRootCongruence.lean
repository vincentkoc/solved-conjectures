import CunninghamJonesRationalRootLifts
import CunninghamJonesRootIteration

/-! Each polynomial iteration recovers another block of binary digits. -/
namespace CunninghamChain.JonesRootLifts
open Polynomial

private theorem integer_fixed {t j y k : ℕ} (r : RootData t j y) (h : j*k≤t) :
    (y:ℤ) ≡ 1-(2:ℤ)^j*(3*(y:ℤ)^(j+1)) [ZMOD ((2:ℤ)^j)^k] := by
  have eq : (y:ℤ)+3*(2:ℤ)^j*(y:ℤ)^(j+1)=1+(2:ℤ)^t*(2*y+1) := by
    exact_mod_cast r.fixedPoint
  apply Int.modEq_iff_dvd.mpr
  rw [←pow_mul,show 1-(2:ℤ)^j*(3*(y:ℤ)^(j+1))-y = -((2:ℤ)^t*(2*y+1)) by linarith only [eq]]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) h) _)

theorem iterated_root {t j y n : ℕ} (r : RootData t j y) (size : j*(n+1)≤t) :
    (y:ℤ) ≡ (iteratePoly j n).eval₂ (Nat.castRingHom ℤ) (-((2:ℤ)^j))
      [ZMOD ((2:ℤ)^j)^(n+1)] := by
  let B := (2:ℤ)^j
  induction n with
  | zero =>
    have fixed := integer_fixed (k:=1) r size
    have h : 1-B*(3*(y:ℤ)^(j+1)) ≡ 1 [ZMOD B^1] := by
      apply Int.modEq_iff_dvd.mpr
      rw [pow_one,show 1-(1-B*(3*(y:ℤ)^(j+1)))=B*(3*(y:ℤ)^(j+1)) by ring]
      exact dvd_mul_right ..
    exact (by simpa only [iteratePoly,eval₂_one] using fixed.trans h)
  | succ n ih =>
    let p := (iteratePoly j n).eval₂ (Nat.castRingHom ℤ) (-B)
    have old : (y:ℤ)≡p [ZMOD B^(n+1)] := ih (by nlinarith only [size])
    have effect : B*(3*(y:ℤ)^(j+1)) ≡ B*(3*p^(j+1)) [ZMOD B*B^(n+1)] :=
      ((old.pow (j+1)).mul_left 3).mul_left'
    rw [mul_comm B (B^(n+1)),←pow_succ] at effect
    have lifted := (integer_fixed r size).trans (effect.sub_left 1)
    simp only [iteratePoly,eval₂_add,eval₂_one,eval₂_mul,eval₂_X,eval₂_ofNat,eval₂_pow] at ⊢
    simpa only [neg_mul,sub_eq_add_neg,p,B] using lifted

#print axioms iterated_root
end CunninghamChain.JonesRootLifts
