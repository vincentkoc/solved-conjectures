import Erdos478CertifiedFactorialPowers
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! Coefficient certificates for the consecutive-product polynomial and its
formal derivative over every commutative ring of the given characteristic. -/

namespace Erdos478.FrobeniusCertificates
open Polynomial

noncomputable def poly {R : Type*} [CommSemiring R] (a : List ℕ) : R[X] := val X a

theorem val_map {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A →+* B) (x : A) (a : List ℕ) :
    f (val x a)=val (f x) a := by
  induction a with
  | nil => exact map_zero _
  | cons c a ih => simp only [val,map_add,map_natCast,map_mul,ih]

theorem eval_poly {R : Type*} [CommSemiring R] (x : R) (a : List ℕ) :
    (poly (R:=R) a).eval x=val x a := by
  simpa only [poly,coe_evalRingHom,eval_X] using val_map (evalRingHom x) X a

def negateCoeff (q a : ℕ) := q-a%q

theorem cast_negateCoeff {R : Type*} [CommRing R] (q : ℕ) [CharP R q] (pos : 0<q) (a : ℕ) :
    (negateCoeff q a : R)=-(a:R) := by
  rw [negateCoeff,Nat.cast_sub (Nat.mod_lt _ pos).le,CharP.cast_eq_zero R q,zero_sub,←CharP.cast_eq_mod R q]

def fallingVector (q : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k+1 => times q (fallingVector q k) [negateCoeff q k,1]

def gapVector (q k : ℕ) := plus q (fallingVector q k) [negateCoeff q 1]

theorem falling_value {R : Type*} [CommRing R] (q : ℕ) [CharP R q] (pos : 0<q) (x : R) (k : ℕ) :
    val x (fallingVector q k)=(descPochhammer R k).eval x := by
  induction k with
  | zero => simp [fallingVector,val]
  | succ k ih =>
    rw [fallingVector,val_times,ih,descPochhammer_succ_right,eval_mul]
    simp [val,cast_negateCoeff (R:=R) q pos,sub_eq_add_neg,add_comm]

theorem gap_value {R : Type*} [CommRing R] (q : ℕ) [CharP R q] (pos : 0<q) (x : R) (k : ℕ) :
    val x (gapVector q k)=(descPochhammer R k).eval x-1 := by
  rw [gapVector,val_plus,falling_value q pos]
  simp [val,cast_negateCoeff (R:=R) q pos,sub_eq_add_neg]

theorem gap_polynomial {R : Type*} [CommRing R] (q : ℕ) [CharP R q] (pos : 0<q) (k : ℕ) :
    poly (R:=R) (gapVector q k)=descPochhammer R k-1 := by
  have h (j : ℕ) : (descPochhammer R[X] j).eval X=descPochhammer R j := by
    induction j with
    | zero => simp
    | succ j hj => simp only [descPochhammer_succ_right,eval_mul,eval_sub,eval_X,eval_natCast,hj]
  exact (gap_value q pos (X:R[X]) k).trans (by rw [h])

def derivativeCoeffs (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | _::v => plus q v (0::derivativeCoeffs q v)

theorem derivative_poly {R : Type*} [CommRing R] (q : ℕ) [CharP R q] (v : List ℕ) :
    (poly (R:=R) v).derivative=poly (derivativeCoeffs q v) := by
  induction v with
  | nil => simp [poly,val,derivativeCoeffs]
  | cons a v ih =>
    change derivative ((a:R[X])+X*poly v) = val X (plus q v (0::derivativeCoeffs q v))
    rw [val_plus,derivative_add,derivative_natCast,derivative_mul,derivative_X,ih]
    simp [val,poly]

#print axioms gap_polynomial
#print axioms derivative_poly
end Erdos478.FrobeniusCertificates
