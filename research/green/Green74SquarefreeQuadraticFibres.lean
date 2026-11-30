import Mathlib

/-! Low-degree polynomial identities behind the projective cap. -/

namespace Green74SquarefreeQuadraticFibres

open Polynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Evaluation at an element of degree at least five detects polynomial
identities of degree at most four. -/
theorem faithful {t : F} (ht : 5 ≤ (minpoly K t).natDegree) {P Q : K[X]}
    (hp : P.natDegree ≤ 4) (hq : Q.natDegree ≤ 4) (e : aeval t P = aeval t Q) :
    P = Q := by
  by_contra ne
  have van : aeval t (P-Q)=0 := by simp [map_sub,e]
  have bound := natDegree_le_of_dvd (minpoly.dvd K t van) (sub_ne_zero.mpr ne)
  have upper := (natDegree_sub_le P Q).trans (max_le hp hq)
  omega

/-- A quadratic containing both roots of a squarefree quadratic is a scalar
multiple of it. The divisibility test permits an arbitrary square multiplier. -/
theorem scalar {P Q : K[X]} (sf : Squarefree P) (deg : P.natDegree=2)
    (small : Q.natDegree ≤ 2) (square : P ∣ Q^2) : ∃ c : K, Q = C c * P := by
  obtain ⟨S,e⟩ := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp square
  by_cases hs : S=0
  · exact ⟨0,by simp [e,hs]⟩
  have hp : P ≠ 0 := fun z => by simp [z] at deg
  have degree := natDegree_mul hp hs
  rw [← e,deg] at degree
  have hz : S.natDegree=0 := by omega
  refine ⟨S.coeff 0,?_⟩
  calc Q = P*S := e
       _ = S*P := mul_comm _ _
       _ = _ := congrArg (· * P) (eq_C_of_natDegree_eq_zero hz)

/-- If the mixed product of two nonzero representatives is itself represented
by a quadratic, squarefreeness of the first representative forces proportionality. -/
theorem proportional {t x y : F} (ht : 5 ≤ (minpoly K t).natDegree)
    (hx : x ≠ 0) {P Q R : K[X]} (sf : Squarefree P) (deg : P.natDegree=2)
    (qdeg : Q.natDegree ≤ 2) (rdeg : R.natDegree ≤ 2)
    (xx : x^2=aeval t P) (xy : x*y=aeval t Q) (yy : y^2=aeval t R) :
    ∃ c : K, y = algebraMap K F c*x := by
  have e : Q^2=P*R := by
    apply faithful ht
    · have h := natDegree_pow_le (p := Q) (n := 2)
      omega
    · have h := natDegree_mul_le (p := P) (q := R)
      omega
    · rw [map_pow,map_mul,← xx,← xy,← yy]
      ring
  obtain ⟨c,hc⟩ := scalar sf deg qdeg (e ▸ dvd_mul_right _ _)
  refine ⟨c,mul_left_cancel₀ hx ?_⟩
  rw [xy,hc,map_mul,aeval_C,← xx]
  ring

end Green74SquarefreeQuadraticFibres

#print axioms Green74SquarefreeQuadraticFibres.faithful
#print axioms Green74SquarefreeQuadraticFibres.scalar
#print axioms Green74SquarefreeQuadraticFibres.proportional
