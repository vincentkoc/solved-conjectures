import HosoyaPrimePolynomialRoots

/-! Local witnesses for integral index polynomials with a prescribed
leading coefficient. -/
namespace Arxiv.«2211.10788».LeadingCoefficient
open Polynomial PrimeFibre
noncomputable section

def linear (a : ℕ) : ℤ[X] := C (a:ℤ)*X-1

def quadratic (a b : ℕ) : ℤ[X] := linear a*linear b

def unitQuadratic (a : ℕ) : ℤ[X] := X^2-X+C (a:ℤ)

def cubic (a : ℕ) : ℤ[X] := linear a*unitQuadratic a

theorem linear_unit_root {a m : ℕ} (cp : a.Coprime m) : UnitRoot (linear a) m := by
  obtain ⟨u,v,eq⟩ := cp.isCoprime
  refine ⟨u,⟨a,v,by linear_combination eq⟩, -v,?_⟩
  simp only [linear,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  linear_combination eq

private theorem unit_mul_left {f g : ℤ[X]} {m : ℕ} (h : UnitRoot f m) :
    UnitRoot (f*g) m := by
  obtain ⟨z,unit,div⟩ := h
  exact ⟨z,unit,by rw [eval_mul];exact dvd_mul_of_dvd_left div _⟩

private theorem unit_mul_right {f g : ℤ[X]} {m : ℕ} (h : UnitRoot g m) :
    UnitRoot (f*g) m := by rw [mul_comm];exact unit_mul_left h

theorem quadratic_prime_intersective {a b : ℕ} (cp : a.Coprime b) :
    PrimeIntersective (quadratic a b) := by
  apply (prime_power_test _).mpr
  intro p hp e
  by_cases ha : p∣a
  · have hb : ¬p∣b := by intro h;exact hp.not_dvd_one (cp ▸ Nat.dvd_gcd ha h)
    exact unit_mul_right (linear_unit_root ((hp.coprime_iff_not_dvd.mpr hb).symm.pow_right _))
  · exact unit_mul_left (linear_unit_root ((hp.coprime_iff_not_dvd.mpr ha).symm.pow_right _))

private theorem lift_quadratic {a p : ℕ} (dvd : p∣a) (e : ℕ) :
    ∃ z : ℤ, (p:ℤ)∣z-1 ∧ (p:ℤ)^(e+1)∣z^2-z+a := by
  induction e with
  | zero =>
    refine ⟨1,by simp,?_⟩
    simpa using (show (p:ℤ)∣(a:ℤ) by exact_mod_cast dvd)
  | succ e ih =>
    obtain ⟨z,c,h⟩ := ih
    let v := z^2-z+a
    have pv : (p:ℤ)∣v := dvd_trans (dvd_pow_self _ (by omega : e+1≠0)) h
    have factor : (p:ℤ)∣ 2-2*z+v := by
      rw [show 2-2*z+v=(-2)*(z-1)+v by ring]
      exact dvd_add (dvd_mul_of_dvd_right c _) pv
    refine ⟨z-v,?_,?_⟩
    · rw [show z-v-1=z-1-v by ring]
      exact dvd_sub c pv
    · rw [show (z-v)^2-(z-v)+a=v*(2-2*z+v) by dsimp [v];ring,pow_succ]
      exact mul_dvd_mul h factor

theorem cubic_prime_intersective (a : ℕ) : PrimeIntersective (cubic a) := by
  apply (prime_power_test _).mpr
  intro p hp e
  by_cases ha : p∣a
  · obtain ⟨z,c,h⟩ := lift_quadratic ha e
    have same : z ≡ 1 [ZMOD (p:ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      simpa only [neg_sub] using dvd_neg.mpr c
    have unit := root_class_unit same (isCoprime_one_left (x:=(p:ℤ)))
    apply unit_mul_right
    exact ⟨z,by simpa only [Nat.cast_pow] using (unit.pow_right : IsCoprime z ((p:ℤ)^(e+1))),by simpa [unitQuadratic] using h⟩
  · exact unit_mul_left (linear_unit_root ((hp.coprime_iff_not_dvd.mpr ha).symm.pow_right _))

#print axioms quadratic_prime_intersective
#print axioms cubic_prime_intersective
end
end Arxiv.«2211.10788».LeadingCoefficient
