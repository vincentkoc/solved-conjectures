import Green33DefectOneParityLayers
import Green33DefectOneProjectedDouble

/-! Adjoin a translate of one tile to pass from a tiling of the
odd parity coset to a full tiling. On an odd quotient the translate
can be chosen in the kernel, doubling the corresponding mask. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [DecidableEq G] [Fintype G] [DecidableEq K] in
theorem odd_shift (π:G→+ZMod 2) (onto:Function.Surjective π) (φ:G→+K) (odd:Odd (Fintype.card K)):
    ∃ t:G,π t=1 ∧ φ t=0:=by
  obtain ⟨s,h⟩:=onto 1
  refine ⟨Fintype.card K • s,?_,by rw [map_nsmul,card_nsmul_eq_zero]⟩
  rw [map_nsmul,h]
  obtain ⟨j,hj⟩:=odd
  rw [hj,add_nsmul,mul_nsmul]
  rw [show (2:ℕ) • (1:ZMod 2)=0 by decide,nsmul_zero,one_nsmul,zero_add]

theorem extend_tile (π:G→+ZMod 2) (t:G) (bit:π t=1) (A B:Mask G) (tile:A*B=labels (groupFiber π 1)):
    A*(B+B*pt t)=whole G:=by
  rw [mul_add,←mul_assoc,tile]
  ext z
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,shift_coeff,labels_coeff,groupFiber,
    mem_filter,mem_univ,true_and,map_sub,bit,whole,vector_coeff]
  rcases show π z=0 ∨ π z=1 from (by generalize π z=w;fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl) with h|h <;> rw [h] <;> decide

omit [Fintype G] [DecidableEq G] in
theorem positive_extension (B:Mask G) (pb:∀ z,0≤B.coeff z) (t:G):∀ z,0≤(B+B*pt t).coeff z:=by
  intro z
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,shift_coeff]
  exact add_nonneg (pb _) (pb _)

omit [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] in
theorem push_extension (φ:G→+K) (t:G) (kill:φ t=0) (B:Mask G):
    push φ (B+B*pt t)=2*push φ B:=by
  simp only [map_add,map_mul,pt,push_point,kill,←AddMonoidAlgebra.one_def,mul_one,two_mul]

theorem half_projection (π:G→+ZMod 2) (sur:Function.Surjective π) (φ:G→+K) (onto:Function.Surjective φ)
    (odd:Odd (Fintype.card K)) (A B:Mask G) (a:ℕ) (pos:0<a) (mass:total A=a) (pa:∀ z,0≤A.coeff z)
    (pb:∀ z,0≤B.coeff z) (tile:A*B=labels (groupFiber π 1)) (cp:a.Coprime (Fintype.card K)):
    ∀ x y:K,(push φ B).coeff x=(push φ B).coeff y:=by
  obtain ⟨t,bit,kill⟩:=odd_shift π sur φ odd
  have h:=coprime_projection A (B+B*pt t) a pos mass pa (positive_extension B pb t)
    (extend_tile π t bit A B tile) φ onto cp
  rw [push_extension φ t kill] at h
  intro x y
  have eq:=h x y
  rw [two_mul] at eq
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at eq
  omega

theorem half_plain (π:G→+ZMod 2) (sur:Function.Surjective π) (φ:G→+K) (onto:Function.Surjective φ)
    (odd:Odd (Fintype.card K)) (A B:Mask G) (tile:A*B=labels (groupFiber π 1)):
    2*(push φ A*push φ B)=((groupFiber φ 0).card:Mask K)*whole K:=by
  obtain ⟨t,bit,kill⟩:=odd_shift π sur φ odd
  have h:=congrArg (push φ) (extend_tile π t bit A B tile)
  rw [map_mul,push_extension φ t kill,push_whole φ onto] at h
  calc _=push φ A*(2*push φ B):=by ring
       _=_:=h

theorem half_double (π:G→+ZMod 2) (sur:Function.Surjective π) (φ:G→+K) (onto:Function.Surjective φ)
    (odd:Odd (Fintype.card K)) (A B:Mask G) (a:ℕ) (pos:0<a) (mass:total A=a) (pa:∀ z,0≤A.coeff z)
    (pb:∀ z,0≤B.coeff z) (tile:A*B=labels (groupFiber π 1)):
    2*(push (doubling K) (push φ A)*push φ B)=((groupFiber φ 0).card:Mask K)*whole K:=by
  obtain ⟨t,bit,kill⟩:=odd_shift π sur φ odd
  have h:=projected_double A (B+B*pt t) a pos mass pa (positive_extension B pb t)
    (extend_tile π t bit A B tile) φ onto odd
  rw [push_extension φ t kill] at h
  calc _=push (doubling K) (push φ A)*(2*push φ B):=by ring
       _=_:=h

#print axioms extend_tile
#print axioms half_projection
#print axioms half_double
end
end Green33FiniteDefectOne
