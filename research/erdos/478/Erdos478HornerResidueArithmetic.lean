import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! Dense coefficient identities for independently supplied modular certificates.
The coefficients are read in increasing order. Equality ignores trailing zeros. -/

namespace Erdos478.FrobeniusCertificates

def val {R : Type*} [CommSemiring R] (x : R) : List ℕ → R
  | [] => 0
  | a::v => a+x*val x v

def plus (q : ℕ) : List ℕ → List ℕ → List ℕ
  | [],b => b
  | a,[] => a
  | a::v,b::w => ((a+b)%q)::plus q v w

def scale (q a : ℕ) (v : List ℕ) : List ℕ := v.map (fun b ↦ (a*b)%q)

def times (q : ℕ) : List ℕ → List ℕ → List ℕ
  | [],_ => []
  | a::v,b => plus q (scale q a b) (0::times q v b)

def reduced : List ℕ → List ℕ
  | [] => []
  | a::v =>
    match reduced v with
    | [] => if a=0 then [] else [a]
    | b::w => a::b::w

theorem val_plus {R : Type*} [CommSemiring R] (q : ℕ) [CharP R q] (x : R) (a b : List ℕ) :
    val x (plus q a b)=val x a+val x b := by
  induction a generalizing b with
  | nil => simp [val,plus]
  | cons c a ih =>
    cases b with
    | nil => simp [val,plus]
    | cons e b =>
      simp only [plus,val,←CharP.cast_eq_mod R q,Nat.cast_add,ih]
      ring

theorem val_scale {R : Type*} [CommSemiring R] (q : ℕ) [CharP R q] (x : R) (a : ℕ) (b : List ℕ) :
    val x (scale q a b)=a*val x b := by
  induction b with
  | nil => simp [scale,val]
  | cons c b ih =>
    change ((a*c)%q:ℕ)+x*val x (scale q a b) = (a:R)*(c+x*val x b)
    rw [←CharP.cast_eq_mod R q,Nat.cast_mul,ih]
    ring

theorem val_times {R : Type*} [CommSemiring R] (q : ℕ) [CharP R q] (x : R) (a b : List ℕ) :
    val x (times q a b)=val x a*val x b := by
  induction a with
  | nil => simp [times,val]
  | cons c a ih =>
    rw [times,val_plus,val_scale,val,val,ih]
    push_cast
    ring

theorem val_reduced {R : Type*} [CommSemiring R] (x : R) (a : List ℕ) :
    val x (reduced a)=val x a := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    rw [reduced]
    cases h : reduced a with
    | nil =>
      rw [h] at ih
      have zero : val x a=0 := ih.symm
      by_cases hz : c=0 <;> simp [hz,val,zero]
    | cons e v =>
      rw [h] at ih
      change (c:R)+x*val x (e::v)=c+x*val x a
      rw [ih]

theorem val_eq {R : Type*} [CommSemiring R] (x : R) {a b : List ℕ}
    (same : reduced a=reduced b) : val x a=val x b := by
  rw [←val_reduced x a,same,val_reduced]

#print axioms val_times
#print axioms val_eq
end Erdos478.FrobeniusCertificates
