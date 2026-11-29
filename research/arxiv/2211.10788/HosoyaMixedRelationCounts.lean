import HosoyaMixedParityRectangle
import HosoyaEvenSquareRelationCount

/-! Power relations in a rectangle of unequal Hosoya radical orders. -/

namespace Arxiv.«2211.10788».HosoyaRadicalDegrees

open Finset HosoyaRadicalClasses HosoyaEvenRadicals
open scoped Classical
noncomputable section

private theorem exponent_equation {m i j : ℕ} (hj : 0 < j) (size : 2*m=i*j) (v b : ℕ) :
    j*v=m*b ↔ 2*v=i*b := by
  constructor
  · intro eq
    apply Nat.eq_of_mul_eq_mul_left hj
    nlinarith only [congrArg (fun z : ℕ => z*b) size,congrArg (fun z : ℕ => 2*z) eq]
  · intro eq
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    nlinarith only [congrArg (fun z : ℕ => z*b) size,congrArg (fun z : ℕ => j*z) eq]

private theorem horizontal_count (E : Type*) [Field E] :
    (univ.filter (fun a : Fin 2 => ∃ y : E, y^2=(-1)^a.val*(11:E)^0)).card =
      if ∃ y : E, y^2= -1 then 2 else 1 := by
  let test := fun a : Fin 2 => ∃ y : E, y^2=(-1)^a.val*(11:E)^0
  have one : ∃ y : E, y^2=1 := ⟨1,one_pow _⟩
  change (univ.filter test).card=_
  calc
    _ = ∑ a : Fin 2, if test a then 1 else 0 := by rw [←sum_filter test (fun _ => (1:ℕ))];simp
    _ = _ := by
      simp only [Fin.sum_univ_two,test,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one,one,if_true]
      split_ifs <;> rfl

/-- When the shorter radical order is odd, only the square class of minus one contributes. -/
theorem even_mixed_relation_count {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [Algebra Golden E] [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m i j : ℕ} (hm : 0 < m) (hi : 0 < i) (hj : 0 < j) (size : 2*m=i*j)
    {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) :
    (univ.filter (fun p : Fin (2*m) × Fin i =>
      ∃ y : E, y^(2*m)=algebraMap Golden E (A^p.1.val*B^(j*p.2.val)))).card =
      if Even i then squareCount E else if ∃ y : E,y^2= -1 then 2 else 1 := by
  let test (a b : ℕ) := ∃ y : E,y^2=(-1)^a*(11:E)^b
  have local_eq (p : Fin (2*m) × Fin i) :
      (∃ y : E,y^(2*m)=algebraMap Golden E (A^p.1.val*B^(j*p.2.val))) ↔
        ∃ a b : ℕ,p.1.val=m*a ∧ 2*p.2.val=i*b ∧ test a b := by
    rw [square_class_criterion hm prim]
    simp only [exponent_equation hj size,test]
  rw [filter_congr (fun p _ => local_eq p),rectangular_parity_count hm hi test]
  simp only [test,square_parity_count,horizontal_count]

/-- Both coordinates of an odd-order power relation vanish in the shorter rectangle. -/
theorem odd_mixed_relation_count {E : Type*} [Field E] [Algebra Golden E]
    [FiniteDimensional Golden E] [IsAbelianGalois Golden E]
    {n i j : ℕ} (odd : Odd n) (hi : 0 < i) (hj : 0 < j) (size : n=i*j) :
    (univ.filter (fun p : Fin n × Fin i =>
      ∃ y : E, y^n=algebraMap Golden E (A^p.1.val*B^(j*p.2.val)))).card = 1 := by
  let zero : Fin n × Fin i := (⟨0,odd.pos⟩,⟨0,hi⟩)
  suffices eq : (univ.filter (fun p : Fin n × Fin i =>
      ∃ y : E,y^n=algebraMap Golden E (A^p.1.val*B^(j*p.2.val)))) = {zero} by rw [eq,card_singleton]
  ext p
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  rw [abelian_relation_iff E odd]
  constructor
  · rintro ⟨h₁,h₂⟩
    have upper : j*p.2.val<n := (Nat.mul_lt_mul_of_pos_left p.2.isLt hj).trans_eq
      ((Nat.mul_comm j i).trans size.symm)
    have x := Nat.eq_zero_of_dvd_of_lt h₁ p.1.isLt
    have y := Nat.eq_zero_of_dvd_of_lt h₂ upper
    exact Prod.ext (Fin.ext x) (Fin.ext ((Nat.mul_eq_zero.mp y).resolve_left hj.ne'))
  · rintro rfl
    simp [zero]

end
end Arxiv.«2211.10788».HosoyaRadicalDegrees

#print axioms Arxiv.«2211.10788».HosoyaRadicalDegrees.even_mixed_relation_count
#print axioms Arxiv.«2211.10788».HosoyaRadicalDegrees.odd_mixed_relation_count
