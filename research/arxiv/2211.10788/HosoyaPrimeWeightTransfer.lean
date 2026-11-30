import HosoyaOrdinaryPrimeNormalization

/-! The weighted table, small primes, and sparse actual values give the two ordinary-count inequalities. -/
namespace Arxiv.«2211.10788».PrimeRotation

theorem transfer_prime_weights {x D F P W L e s K Z u : ℝ} (xp : 0<x) (dn : 0≤D)
    (ln : 0≤L) (sn : 0≤s) (kn : 0≤K) (up : 0<u) (uo : u≤1)
    (weight : W≤P*L+K*s) (cut : (1-u)*(P*L)≤W+(Z+1)*L) (exc : |F-P|≤e)
    (budget : D*(K*s+(s+1)*L+e*L)≤u*x) (extra : D*Z*L≤u*x) :
    D*(W/x)≤D*(F*L/x)+u ∧ (1-u)*(D*(F*L/x))≤D*(W/x)+2*u := by
  let E := K*s+(s+1)*L+e*L
  have en := (abs_nonneg (F-P)).trans exc
  have d1 := mul_le_mul_of_nonneg_right (abs_le.mp exc).1 ln
  have d2 := mul_le_mul_of_nonneg_right (abs_le.mp exc).2 ln
  have wl : W≤F*L+E := by dsimp [E];nlinarith only [weight,d1,mul_nonneg sn ln,ln]
  have wh : (1-u)*(F*L)≤W+Z*L+E := by
    have shift := mul_le_mul_of_nonneg_left d2 (by linarith : 0≤1-u)
    dsimp [E]
    nlinarith only [cut,shift,mul_nonneg up.le (mul_nonneg en ln),mul_nonneg kn sn,mul_nonneg sn ln]
  have lo := mul_le_mul_of_nonneg_left wl dn
  have hi := mul_le_mul_of_nonneg_left wh dn
  have pay : D*E≤u*x := budget
  constructor
  · apply le_of_mul_le_mul_right (a:=x) _ xp
    field_simp [xp.ne']
    nlinarith only [lo,pay]
  · apply le_of_mul_le_mul_right (a:=x) _ xp
    field_simp [xp.ne']
    nlinarith only [hi,pay,extra]

#print axioms transfer_prime_weights
end Arxiv.«2211.10788».PrimeRotation
