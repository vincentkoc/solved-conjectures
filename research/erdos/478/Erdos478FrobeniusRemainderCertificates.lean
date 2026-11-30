import Erdos478HornerResidueArithmetic

/-! Computable reduction of products at a root of a monic polynomial.
The list of length d gives the coefficients for replacing the power X^d. -/

namespace Erdos478.FrobeniusCertificates

theorem val_tail {R : Type*} [CommSemiring R] (x : R) (v : List ℕ) (c : ℕ) :
    val x (v++[c])=val x v+x^v.length*c := by
  induction v with
  | nil => simp [val]
  | cons b v ih =>
    simp only [List.cons_append,val,List.length_cons,ih,pow_succ]
    ring

theorem length_plus (q : ℕ) {u v : List ℕ} (size : u.length=v.length) :
    (plus q u v).length=u.length := by
  induction u generalizing v with
  | nil => simpa only [plus,List.length_nil] using size.symm
  | cons a u ih =>
    cases v with
    | nil => simp at size
    | cons b v =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at size
      simp only [plus,List.length_cons,ih size]

def shift (q : ℕ) (rule v : List ℕ) : List ℕ :=
  plus q (0::v.dropLast) (scale q (v.getLastD 0) rule)

theorem shift_length (q : ℕ) (rule v : List ℕ) (size : v.length=rule.length) (pos : 0<rule.length) :
    (shift q rule v).length=rule.length := by
  have k : (0::v.dropLast).length=rule.length := by simp only [List.length_cons,List.length_dropLast];omega
  rw [shift,length_plus q (by simpa only [scale,List.length_map] using k),k]

theorem val_shift {R : Type*} [CommSemiring R] (q : ℕ) [CharP R q] (x : R)
    (rule v : List ℕ) (size : v.length=rule.length) (pos : 0<rule.length)
    (power : val x rule=x^rule.length) : val x (shift q rule v) = x*val x v := by
  induction v using List.reverseRecOn with
  | nil => simp only [List.length_nil] at size;omega
  | append_singleton u a _ =>
    rw [shift,val_plus,val_scale,List.dropLast_concat]
    have sz : rule.length=u.length+1 := by simpa using size.symm
    simp only [List.getLastD_eq_getLast?,List.getLast?_concat,Option.getD_some,val,val_tail,power,sz,pow_succ]
    push_cast
    ring

def residuesMul (q : ℕ) (rule v : List ℕ) : List ℕ → List ℕ
  | [] => List.replicate rule.length 0
  | a::u => plus q (scale q a v) (shift q rule (residuesMul q rule v u))

theorem residuesMul_length (q : ℕ) (rule v u : List ℕ) (size : v.length=rule.length) (pos : 0<rule.length) :
    (residuesMul q rule v u).length=rule.length := by
  induction u with
  | nil => simp [residuesMul]
  | cons a u ih =>
    have e : (scale q a v).length=rule.length := by simpa only [scale,List.length_map] using size
    rw [residuesMul,length_plus q (e.trans (shift_length q rule _ ih pos).symm),e]

theorem val_zeros {R : Type*} [CommSemiring R] (x : R) (d : ℕ) : val x (List.replicate d 0)=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ,val,ih]

theorem val_residuesMul {R : Type*} [CommSemiring R] (q : ℕ) [CharP R q] (x : R) (rule v u : List ℕ)
    (size : v.length=rule.length) (pos : 0<rule.length) (power : val x rule=x^rule.length) :
    val x (residuesMul q rule v u)=val x v*val x u := by
  induction u with
  | nil => simp [residuesMul,val,val_zeros]
  | cons a u ih =>
    rw [residuesMul,val_plus,val_scale,val_shift q x rule _ (residuesMul_length q rule v u size pos) pos power,ih,val]
    ring

#print axioms val_shift
#print axioms val_residuesMul
end Erdos478.FrobeniusCertificates
