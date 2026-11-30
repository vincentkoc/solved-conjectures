import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Tactic

/-! The first difference of any nonlinear integer polynomial has positive degree. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Polynomial
noncomputable section

def difference (P : ℤ[X]) := P.comp (X+1)-P

theorem difference_value (P : ℤ[X]) {K : Type*} [CommRing K] (x : K) :
    (difference P).eval₂ (Int.castRingHom K) x =
      P.eval₂ (Int.castRingHom K) (x+1)-P.eval₂ (Int.castRingHom K) x := by
  simp [difference,eval₂_comp]

theorem difference_degree {P : ℤ[X]} (hd : 2≤P.natDegree) : 0 < (difference P).natDegree := by
  by_contra! h
  let c := (difference P).coeff 0
  have poly : difference P = C c := eq_C_of_natDegree_eq_zero (by omega)
  have step (x : ℤ) : P.eval (x+1)=P.eval x+c := by
    have eq := congrArg (fun Q : ℤ[X] => Q.eval x) poly
    simp [difference] at eq
    linarith
  have affine (x : ℤ) : P.eval x=x*c+P.eval 0 := by
    induction x using Int.induction_on with
    | zero => simp
    | succ i ih => rw [step,ih];ring
    | pred i ih =>
      have rel := step (-(i:ℤ)-1)
      rw [sub_add_cancel] at rel
      linarith
  have eq : P = C c*X+C (P.eval 0) := Polynomial.funext (fun x => by simpa [mul_comm] using affine x)
  have cap : (C c*X+C (P.eval 0)).natDegree≤1 := by compute_degree
  rw [←eq] at cap
  omega

#print axioms difference_degree
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
