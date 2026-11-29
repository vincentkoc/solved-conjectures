import Erdos478RationalQuotientCoordinates

/-! # Oriented quotients from rational factorial windows -/
namespace Erdos478.AnchorQuotients

inductive Label (ℓ v : ℕ)
  | one
  | forward (a : Forward ℓ v)
  | backward (a : Forward ℓ v)
deriving DecidableEq

namespace Label
variable {ℓ v : ℕ}
def num : Label ℓ v → ℕ
  | one => 1
  | forward a => a.top
  | backward a => a.bottom

def den : Label ℓ v → ℕ
  | one => 1
  | forward a => a.bottom
  | backward a => a.top

theorem den_pos (a : Label ℓ v) : 0<a.den := by
  cases a with
  | one => exact Nat.one_pos
  | forward a => exact Nat.pow_pos a.base_pos
  | backward a => exact word_pos a.start_pos _

theorem recover (hp : ℓ.Prime) (hv : 0<v) {a b : Label ℓ v} (eq : a.num*b.den=b.num*a.den) : a=b := by
  cases a <;> cases b <;> simp only [num,den,one_mul,mul_one] at eq
  case one.one => rfl
  case one.forward b => exact (b.nonidentity hp hv eq.symm).elim
  case one.backward b => exact (b.nonidentity hp hv eq).elim
  case forward.one a => exact (a.nonidentity hp hv eq).elim
  case backward.one a => exact (a.nonidentity hp hv eq.symm).elim
  case forward.forward a b => exact congrArg forward (Forward.recover hv eq)
  case forward.backward a b => exact (a.separate_inverse hp hv b (by simpa only [mul_comm] using eq)).elim
  case backward.forward a b => exact (a.separate_inverse hp hv b (by simpa only [mul_comm] using eq.symm)).elim
  case backward.backward a b =>
    apply congrArg backward
    apply Forward.recover hv
    simpa only [mul_comm] using eq.symm


/-- A collision modulo p forces p to divide this nonzero integer. -/
def det (a b : Label ℓ v) : ℤ := (a.num:ℤ)*b.den-(b.num:ℤ)*a.den

theorem det_ne (hp : ℓ.Prime) (hv : 0<v) {a b : Label ℓ v} (ne : a≠b) : det a b≠0 := by
  intro z
  apply ne
  apply recover hp hv
  exact_mod_cast sub_eq_zero.mp z

def value (p : ℕ) [Fact p.Prime] (a : Label ℓ v) : ZMod p := (a.num:ZMod p)/(a.den:ZMod p)

theorem prime_dvd_det {p : ℕ} [Fact p.Prime] {a b : Label ℓ v}
    (ha : (a.den:ZMod p)≠0) (hb : (b.den:ZMod p)≠0) (eq : value p a=value p b) :
    p∣(det a b).natAbs := by
  have c := (div_eq_div_iff ha hb).mp eq
  have z : ((det a b : ℤ) : ZMod p)=0 := by push_cast [det]; exact sub_eq_zero.mpr c
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z
  simpa using Int.natAbs_dvd_natAbs.mpr dvd

#print axioms det_ne
#print axioms prime_dvd_det
#print axioms recover
end Label
end Erdos478.AnchorQuotients
