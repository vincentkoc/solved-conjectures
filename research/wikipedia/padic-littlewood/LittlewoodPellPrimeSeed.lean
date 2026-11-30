import FormalConjectures.Wikipedia.LittlewoodConjecture
import Mathlib.NumberTheory.Pell
/-! Positive Pell solutions whose denominator is divisible by a prescribed prime. -/
noncomputable section
open Pell
namespace LittlewoodConjecture.QuadraticPell

theorem prime_scaled_nonsquare {d : ℤ} (hd : ¬ IsSquare d) {p : ℕ} (hp : p.Prime) :
    ¬ IsSquare (d*(p:ℤ)^2) := by
  rintro ⟨a,ha⟩
  have div : (p:ℤ)∣a^2 := by
    rw [sq,←ha]
    exact ⟨d*p,by ring⟩
  obtain ⟨r,hr⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow div
  apply hd
  refine ⟨r,?_⟩
  apply mul_right_cancel₀ (b:=(p:ℤ)^2) (by exact_mod_cast pow_ne_zero 2 hp.ne_zero)
  rw [hr] at ha
  nlinarith only [ha]

theorem divisible_seed {d : ℤ} (positive : 0<d) (hd : ¬ IsSquare d) {p : ℕ} (hp : p.Prime) :
    ∃ a : Solution₁ d,1<a.x ∧ 0<a.y ∧ (p:ℤ)∣a.y := by
  obtain ⟨w,hx,hy⟩ := Solution₁.exists_pos_of_not_isSquare
    (mul_pos positive (sq_pos_of_pos (by exact_mod_cast hp.pos : (0:ℤ)<p))) (prime_scaled_nonsquare hd hp)
  have norm : w.x^2-d*((p:ℤ)*w.y)^2=1 := by convert w.prop using 1 <;> ring
  refine ⟨Solution₁.mk w.x ((p:ℤ)*w.y) norm,hx,?_,⟨w.y,rfl⟩⟩
  exact mul_pos (by exact_mod_cast hp.pos) hy

#print axioms LittlewoodConjecture.QuadraticPell.prime_scaled_nonsquare
#print axioms LittlewoodConjecture.QuadraticPell.divisible_seed
end LittlewoodConjecture.QuadraticPell
