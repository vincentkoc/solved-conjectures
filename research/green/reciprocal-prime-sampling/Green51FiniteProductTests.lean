import Mathlib

/-! # One- and two-coordinate tests in a finite independent sampling law -/

open scoped Pointwise

namespace Green51PrimeTupleSpectra

open Finset
open scoped Classical BigOperators
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

noncomputable def expect (w : α→ℝ) (f : (ι→α)→ℝ) : ℝ := ∑ x, (∏ i, w (x i))*f x

theorem product_test (w : α→ℝ) (g : ι→α→ℝ) :
    expect w (fun x => ∏ i, g i (x i))=∏ i, ∑ a, w a*g i a := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib]

theorem total (w : α→ℝ) (norm : ∑ a,w a=1) : expect (ι:=ι) w (fun _ => 1)=1 := by
  simpa [norm] using product_test w (fun (_ : ι) (_ : α) => (1:ℝ))

theorem one_test (w : α→ℝ) (norm : ∑ a,w a=1) (i : ι) (g : α→ℝ) :
    expect w (fun x => g (x i))=∑ a, w a*g a := by
  have fact (x : ι→α) : (∏ j, (if j=i then g (x j) else 1))=g (x i) := by simp
  have res := product_test w (fun j a => if j=i then g a else 1)
  simp only [fact] at res
  convert res using 1
  calc
    ∑ a, w a*g a = ∏ j : ι, if j=i then (∑ a, w a*g a) else 1 := by simp
    _ = _ := by
      apply prod_congr rfl
      intro j _
      by_cases h : j=i <;> simp [h,norm]

theorem rectangle_test (w : α→ℝ) (norm : ∑ a,w a=1) {i j : ι} (diff : i≠j) (g h : α→ℝ) :
    expect w (fun x => g (x i)*h (x j))=(∑ a,w a*g a)*(∑ a,w a*h a) := by
  let F := fun z a => (if z=i then g a else 1)*(if z=j then h a else 1)
  have left (x : ι→α) : (∏ z, F z (x z))=g (x i)*h (x j) := by
    dsimp only [F]
    rw [prod_mul_distrib]
    simp
  have right (z : ι) : (∑ a, w a*F z a)=
      (if z=i then ∑ a,w a*g a else 1)*(if z=j then ∑ a,w a*h a else 1) := by
    by_cases hi : z=i <;> by_cases hj : z=j <;> simp_all [F]
  simpa only [left,right,prod_mul_distrib,prod_ite_eq',mem_univ,if_true] using product_test w F

theorem two_test (w : α→ℝ) (norm : ∑ a,w a=1) {i j : ι} (diff : i≠j) (f : α→α→ℝ) :
    expect w (fun x => f (x i) (x j))=∑ a, w a * ∑ b, w b*f a b := by
  have expand (x : ι→α) : f (x i) (x j)=∑ a : α, (if x i=a then (1:ℝ) else 0)*f a (x j) := by simp
  unfold expect
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have z := rectangle_test w norm diff (fun b => if b=a then 1 else 0) (f a)
  simpa [expect,mul_ite,mul_sum] using z

end Green51PrimeTupleSpectra

#print axioms Green51PrimeTupleSpectra.expect
#print axioms Green51PrimeTupleSpectra.total
#print axioms Green51PrimeTupleSpectra.product_test
#print axioms Green51PrimeTupleSpectra.one_test
#print axioms Green51PrimeTupleSpectra.rectangle_test
#print axioms Green51PrimeTupleSpectra.two_test
