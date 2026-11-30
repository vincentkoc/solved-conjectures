import Erdos478VerifiedGapFactorizations
import Mathlib.FieldTheory.Separable

/-! Soundness of polynomial remainder and Bézout tests for Frobenius powers. -/

namespace Erdos478.FrobeniusCertificates
open Polynomial

def ruleCoeffs (q : ℕ) (u : List ℕ) := u.map (negateCoeff q)

def variableVector (d : ℕ) := 0::1::List.replicate (d-2) 0

def powerResidue (q : ℕ) (u : List ℕ) (b : List Bool) :=
  powerBits q (ruleCoeffs q u) (variableVector u.length) b

def checkUnit (q : ℕ) (F G A B : List ℕ) :=
  reduced (plus q (times q A F) (times q B G))=[1]

theorem val_rule {R : Type*} [CommRing R] (q : ℕ) [CharP R q] (qp : 0<q)
    (x : R) (u : List ℕ) : val x (ruleCoeffs q u)= -val x u := by
  induction u with
  | nil => simp [ruleCoeffs,val]
  | cons c u ih =>
    change ↑(negateCoeff q c)+x*val x (ruleCoeffs q u)= -((c:R)+x*val x u)
    rw [cast_negateCoeff q qp,ih]
    ring

theorem powerResidue_value {R : Type*} [CommRing R] (q : ℕ) [CharP R q] (qp : 0<q)
    (x : R) (u : List ℕ) (hd : 2≤u.length) (root : val x (u++[1])=0) (bs : List Bool) :
    val x (powerResidue q u bs)=x^exponent bs := by
  have rl : (ruleCoeffs q u).length=u.length := List.length_map _
  have vl : (variableVector u.length).length=(ruleCoeffs q u).length := by
    rw [rl];simp only [variableVector,List.length_cons,List.length_replicate];omega
  have pp : val x (ruleCoeffs q u)=x^(ruleCoeffs q u).length := by
    rw [val_rule _ qp,rl]
    rw [val_tail,Nat.cast_one,mul_one] at root
    exact (neg_eq_of_add_eq_zero_right root)
  have xv : val x (variableVector u.length)=x := by simp [variableVector,val,val_zeros]
  rw [powerResidue,val_powerBits q x _ _ vl (by omega) pp,xv]

theorem unit_value {R : Type*} [CommSemiring R] (q : ℕ) [CharP R q] (x : R) {F G A B : List ℕ}
    (h : checkUnit q F G A B) : val x A*val x F+val x B*val x G=1 := by
  have e := val_eq x (b:=[1]) (show reduced (plus q (times q A F) (times q B G))=reduced [1] from h)
  simpa only [val_plus,val_times,val,Nat.cast_one,mul_zero,add_zero] using e

theorem separable_of_unit {R : Type*} [Field R] (q : ℕ) [CharP R q] {F A B : List ℕ}
    (h : checkUnit q F (derivativeCoeffs q F) A B) : (poly (R:=R) F).Separable := by
  refine ⟨poly A,poly B,?_⟩
  rw [derivative_poly q]
  exact unit_value q X h

/-- The elements fixed by the tested Frobenius power are precisely the roots
of the first factor, throughout any extension of the residue field. -/
theorem fixed_root_test {R : Type*} [Field R] (q k : ℕ) [CharP R q] (qp : 0<q)
    (u v A B : List ℕ) (bs : List Bool) (du : 2≤u.length) (dv : 2≤v.length)
    (factor : reduced (gapVector q k)=reduced (times q (u++[1]) (v++[1])))
    (fixed : reduced (powerResidue q u bs)=reduced [0,1])
    (disjoint : checkUnit q (v++[1]) (plus q (powerResidue q v bs) [0,negateCoeff q 1]) A B)
    (x : R) : val x (u++[1])=0 ↔ val x (gapVector q k)=0 ∧ x^exponent bs=x := by
  have fact := val_eq x factor
  rw [val_times] at fact
  constructor
  · intro root
    have eq := val_eq x fixed
    rw [powerResidue_value q qp x u du root] at eq
    exact ⟨by rw [fact,root,zero_mul],by simpa [val] using eq⟩
  · rintro ⟨root,pow⟩
    rw [fact] at root
    rcases mul_eq_zero.mp root with h|h
    · exact h
    · have one := unit_value q x disjoint
      rw [h,mul_zero,zero_add,val_plus,powerResidue_value q qp x v dv h,pow] at one
      simp [val,cast_negateCoeff (R:=R) q qp] at one

#print axioms powerResidue_value
#print axioms separable_of_unit
#print axioms fixed_root_test
end Erdos478.FrobeniusCertificates
