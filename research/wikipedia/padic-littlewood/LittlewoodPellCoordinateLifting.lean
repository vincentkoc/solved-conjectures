import LittlewoodPellPrimeSeed
/-! The imaginary coordinate of a Pell unit power modulo the square of its imaginary coordinate. -/
noncomputable section
open Pell
namespace LittlewoodConjecture.QuadraticPell

theorem power_coordinates {d M : ℤ} (a : Solution₁ d) (kill : M∣a.y^2) (n : ℕ) :
    ((a^n).x ≡ a.x^n [ZMOD M]) ∧
    ((a^(n+1)).y ≡ (n+1:ℕ)*a.x^n*a.y [ZMOD M]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have yp : a.y∣(a^n).y := by
      clear ih
      induction n with
      | zero => simp
      | succ n it =>
        rw [pow_succ,Solution₁.y_mul]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left it _)
    have vanish : (d*((a^n).y*a.y)) ≡ 0 [ZMOD M] := by
      apply Int.modEq_zero_iff_dvd.mpr
      obtain ⟨r,hr⟩ := yp
      exact kill.trans ⟨d*r,by rw [hr];ring⟩
    have hx : (a^(n+1)).x ≡ a.x^(n+1) [ZMOD M] := by
      rw [pow_succ,Solution₁.x_mul,pow_succ]
      simpa only [add_zero] using (ih.1.mul_right a.x).add vanish
    refine ⟨hx,?_⟩
    rw [pow_succ (a:=a) (n:=n+1),Solution₁.y_mul]
    refine ((hx.mul_right a.y).add (ih.2.mul_right a.x)).trans ?_
    apply Int.modEq_iff_dvd.mpr
    refine ⟨0,?_⟩
    push_cast
    rw [pow_succ]
    ring

theorem raise_prime {d : ℤ} (a : Solution₁ d) {p : ℕ} (hp : 0<p) {k : ℕ} (hk : 0<k)
    (div : (p:ℤ)^k∣a.y) : (p:ℤ)^(k+1)∣(a^p).y := by
  have kill : (p:ℤ)^(k+1)∣a.y^2 := by
    obtain ⟨z,hz⟩ := div
    rw [hz,mul_pow,←pow_mul]
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow _ (by omega)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h := (power_coordinates a kill l).2
  apply Int.modEq_zero_iff_dvd.mp
  apply h.trans
  apply Int.modEq_zero_iff_dvd.mpr
  obtain ⟨z,hz⟩ := div
  refine ⟨a.x^l*z,?_⟩
  rw [hz,pow_succ]
  ring

theorem prime_tower {d : ℤ} (a : Solution₁ d) {p : ℕ} (hp : 0<p) (div : (p:ℤ)∣a.y) (k : ℕ) :
    (p:ℤ)^(k+1)∣(a^(p^k)).y := by
  induction k with
  | zero => simpa using div
  | succ k ih =>
    rw [pow_succ p, pow_mul]
    exact raise_prime _ hp (by omega) ih

#print axioms LittlewoodConjecture.QuadraticPell.power_coordinates
#print axioms LittlewoodConjecture.QuadraticPell.raise_prime
#print axioms LittlewoodConjecture.QuadraticPell.prime_tower
end LittlewoodConjecture.QuadraticPell
