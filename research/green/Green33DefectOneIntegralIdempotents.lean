import Mathlib

/-! Two scalar multiples of idempotents that agree modulo a prime
coprime to the scalar agree modulo every power of that prime. -/
namespace Green33FiniteDefectOne
variable {R:Type*} [CommRing R]

theorem cubic_difference (C P Q:R) (hp:P^2=C*P) (hq:Q^2=C*Q):
    (P-Q)^3=C^2*(P-Q):=by
  linear_combination (P+C-3*Q)*hp+(3*P-Q-C)*hq

theorem idempotent_lifts (p C P Q:R) (hp:P^2=C*P) (hq:Q^2=C*Q)
    (unit:IsCoprime (C^2) p) (seed:p∣P-Q) (n:ℕ):p^n∣P-Q:=by
  obtain ⟨a,b,one⟩:=unit
  have h:=cubic_difference C P Q hp hq
  have step:P-Q=(P-Q)*(a*(P-Q)^2+b*p):=by
    linear_combination -(P-Q)*one-a*h
  have div:p∣a*(P-Q)^2+b*p:=dvd_add ((seed.trans (dvd_pow_self _ (by decide:2≠0))).trans (dvd_mul_left _ _)) (dvd_mul_left _ _)
  induction n with
  | zero=>simp
  | succ n prev=>
    have prod:=mul_dvd_mul prev div
    rwa [←pow_succ,←step] at prod

#print axioms cubic_difference
#print axioms idempotent_lifts
end Green33FiniteDefectOne
