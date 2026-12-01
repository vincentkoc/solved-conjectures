import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! On a field of order four, each bijection fixing zero and one is a
field isomorphism. Addition and multiplication can both be recovered
from the three excluded values. -/
namespace Erdos722.TransversalGrids
open Finset

theorem remaining_point {A : Type*} [Fintype A] (size : Fintype.card A=4)
    {a b c x y : A} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (xa : x≠a) (xb : x≠b) (xc : x≠c) (ya : y≠a) (yb : y≠b) (yc : y≠c) : x=y := by
  classical
  by_contra ne
  have card : ({x,y,a,b,c} : Finset A).card=5 := by simp [ne,xa,xb,xc,ya,yb,yc,ab,ac,bc]
  have bound := card_le_univ ({x,y,a,b,c} : Finset A)
  omega

variable {S F : Type*} [Field S] [Field F] [CharP S 2] [CharP F 2] [Fintype F]

theorem four_scalar_add (sf : Fintype.card F=4) (e : S ≃ F) (e0 : e 0=0) (x y : S) :
    e (x+y)=e x+e y := by
  by_cases x0 : x=0
  · simp [x0,e0]
  by_cases y0 : y=0
  · simp [y0,e0]
  by_cases eq : x=y
  · simp [eq,CharTwo.add_self_eq_zero,e0]
  have ex : e x≠0 := e0 ▸ e.injective.ne x0
  have ey : e y≠0 := e0 ▸ e.injective.ne y0
  have ez : x+y≠0 := fun h ↦ eq (CharTwo.add_eq_zero.mp h)
  apply remaining_point sf ex.symm ey.symm (e.injective.ne eq) (e0 ▸ e.injective.ne ez)
    (e.injective.ne (by simpa using y0)) (e.injective.ne (by simpa using x0))
  · exact fun h ↦ eq (e.injective (CharTwo.add_eq_zero.mp h))
  · simpa using ey
  · simpa using ex

omit [Field S] [Field F] [CharP S 2] [CharP F 2] [Fintype F] in
theorem square_ne_one {k : Type*} [Field k] [CharP k 2] {a : k} (h : a≠1) : a*a≠1 := by
  intro he
  have cases' := sq_eq_one_iff.mp (show a^2=1 by rwa [pow_two])
  exact h (cases'.elim id (by simp only [CharTwo.neg_eq];exact id))

theorem four_scalar_mul (sf : Fintype.card F=4) (e : S ≃ F) (e0 : e 0=0) (e1 : e 1=1) (x y : S) :
    e (x*y)=e x*e y := by
  by_cases x0 : x=0
  · simp [x0,e0]
  by_cases y0 : y=0
  · simp [y0,e0]
  by_cases x1 : x=1
  · simp [x1,e1]
  by_cases y1 : y=1
  · simp [y1,e1]
  have ex : e x≠0 := e0 ▸ e.injective.ne x0
  have ey : e y≠0 := e0 ▸ e.injective.ne y0
  have ex1 : e x≠1 := e1 ▸ e.injective.ne x1
  have ey1 : e y≠1 := e1 ▸ e.injective.ne y1
  have left : e (x*y)≠e x := e.injective.ne (fun eq ↦ y1 (mul_left_cancel₀ x0 (eq.trans (mul_one x).symm)))
  have right : e (x*y)≠e y := e.injective.ne (fun eq ↦ x1 (mul_right_cancel₀ y0 (eq.trans (one_mul y).symm)))
  have l' : e x*e y≠e x := fun eq ↦ ey1 (mul_left_cancel₀ ex (eq.trans (mul_one _).symm))
  have r' : e x*e y≠e y := fun eq ↦ ex1 (mul_right_cancel₀ ey (eq.trans (one_mul _).symm))
  have z : e (x*y)≠0 := e0 ▸ e.injective.ne (mul_ne_zero x0 y0)
  by_cases eq : x=y
  · subst y
    exact remaining_point sf zero_ne_one ex.symm ex1.symm z (e1 ▸ e.injective.ne (square_ne_one x1)) left
      (mul_ne_zero ex ex) (square_ne_one ex1) l'
  · exact remaining_point sf ex.symm ey.symm (e.injective.ne eq) z left right (mul_ne_zero ex ey) l' r'

theorem four_scalar_isomorphism (sf : Fintype.card F=4) (e : S ≃ F) (e0 : e 0=0) (e1 : e 1=1) :
    ∃ σ : S ≃+* F,∀ x,σ x=e x := ⟨⟨e,four_scalar_mul sf e e0 e1,four_scalar_add sf e e0⟩,fun _ ↦ rfl⟩

#print axioms remaining_point
#print axioms four_scalar_add
#print axioms square_ne_one
#print axioms four_scalar_mul
#print axioms four_scalar_isomorphism
end Erdos722.TransversalGrids
