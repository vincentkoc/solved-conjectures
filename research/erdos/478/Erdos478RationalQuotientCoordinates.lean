import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! # Distinct rational factorial quotients at fractions with a common prime valuation -/

namespace Erdos478.AnchorQuotients

/-- Numerator of a forward factorial quotient with first scaled factor `x`. -/
def word (q x : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => word q x h * (x+q*h)

theorem word_pos {q x : ℕ} (hx : 0<x) (h : ℕ) : 0<word q x h := by
  induction h with
  | zero => exact Nat.one_pos
  | succ h ih => exact Nat.mul_pos ih (by omega)

theorem word_coprime {q x : ℕ} (hx : x.Coprime q) (h : ℕ) : (word q x h).Coprime q := by
  induction h with
  | zero => exact Nat.coprime_one_left _
  | succ h ih => exact ih.mul_left ((Nat.coprime_add_mul_left_left x q h).mpr hx)

theorem word_mono (q h : ℕ) : Monotone (fun x => word q x h) := by
  intro x y xy
  induction h with
  | zero => rfl
  | succ h ih => exact Nat.mul_le_mul ih (Nat.add_le_add_right xy _)

theorem word_strict (q : ℕ) {h : ℕ} (hh : 0<h) : StrictMono (fun x => word q x h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  intro x y hxy
  exact (Nat.mul_le_mul_right _ (word_mono q k hxy.le)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hxy _) (word_pos (by omega : 0<y) k))

/-- Each nonconstant quotient is a reduced fraction with denominator `q^h`.
A fixed nonzero valuation of `q` determines the gap length `h` from this denominator. -/
@[ext] structure Forward (ℓ v : ℕ) where
  q : ℕ
  x : ℕ
  h : ℕ
  base_pos : 0<q
  start_pos : 0<x
  gap_pos : 0<h
  reduced : x.Coprime q
  valuation : q.factorization ℓ=v
deriving DecidableEq

namespace Forward
variable {ℓ v : ℕ}

def top (a : Forward ℓ v) := word a.q a.x a.h
def bottom (a : Forward ℓ v) := a.q^a.h

theorem coprime (a : Forward ℓ v) : a.top.Coprime a.bottom :=
  (word_coprime a.reduced a.h).pow_right _

theorem bottom_valuation (a : Forward ℓ v) : a.bottom.factorization ℓ=a.h*v := by
  simp [bottom,Nat.factorization_pow,a.valuation]

theorem recover (hv : 0<v) {a b : Forward ℓ v} (eq : a.top*b.bottom=b.top*a.bottom) : a=b := by
  have da : a.bottom∣b.bottom := a.coprime.symm.dvd_of_dvd_mul_left (eq ▸ dvd_mul_left _ _)
  have db : b.bottom∣a.bottom := b.coprime.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_left _ _)
  have den := Nat.dvd_antisymm da db
  have eqh : a.h=b.h := Nat.eq_of_mul_eq_mul_right hv
    (a.bottom_valuation.symm.trans ((congrArg (fun n : ℕ => n.factorization ℓ) den).trans b.bottom_valuation))
  have eqpow : a.q^a.h=b.q^a.h := by simpa only [bottom,←eqh] using den
  have eqq := Nat.pow_left_injective a.gap_pos.ne' eqpow
  have num : a.top=b.top := Nat.eq_of_mul_eq_mul_right (show 0<b.bottom from Nat.pow_pos b.base_pos) (by simpa only [den] using eq)
  have eqx : a.x=b.x := (word_strict a.q a.gap_pos).injective (by simpa only [top,←eqq,←eqh] using num)
  exact Forward.ext eqq eqx eqh
theorem prime_dvd_bottom (hv : 0<v) (a : Forward ℓ v) : ℓ∣a.bottom := by
  by_contra nd
  have z := Nat.factorization_eq_zero_of_not_dvd nd
  rw [a.bottom_valuation] at z
  exact (Nat.mul_pos a.gap_pos hv).ne' z

theorem prime_not_dvd_top (hp : ℓ.Prime) (hv : 0<v) (a : Forward ℓ v) : ¬ℓ∣a.top :=
  fun ht => hp.not_dvd_one (by simpa [a.coprime.gcd_eq_one] using Nat.dvd_gcd ht (a.prime_dvd_bottom hv))

theorem separate_inverse (hp : ℓ.Prime) (hv : 0<v) (a b : Forward ℓ v) : a.top*b.top≠a.bottom*b.bottom := by
  intro eq
  have div : ℓ∣a.top*b.top := eq ▸ dvd_mul_of_dvd_left (a.prime_dvd_bottom hv) b.bottom
  exact (hp.dvd_mul.mp div).elim (a.prime_not_dvd_top hp hv) (b.prime_not_dvd_top hp hv)

theorem nonidentity (hp : ℓ.Prime) (hv : 0<v) (a : Forward ℓ v) : a.top≠a.bottom :=
  fun eq => a.prime_not_dvd_top hp hv (eq ▸ a.prime_dvd_bottom hv)
#print axioms recover
#print axioms separate_inverse
end Forward
#print axioms word_strict
end Erdos478.AnchorQuotients
