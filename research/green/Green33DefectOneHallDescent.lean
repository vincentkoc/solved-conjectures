import Green33DefectOnePrimeDescent
import Green33DefectOneFiberDilations

/-! Every dilation coprime to the scalar and the order of the second
factor preserves a scaled idempotent in the integral fibre quotient. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {E F:Type} [AddCommGroup E] [AddCommGroup F] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]

theorem scale_mul {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (a b:ℕ) (X:Mask G):
    push (scale (a*b) G) X=push (scale a G) (push (scale b G) X):=by
  rw [push_comp]
  congr 2
  ext x
  change (a*b) • x=a • b • x
  rw [mul_comm a b,mul_nsmul]

theorem hall_descent (C:ℕ) (A:Mask (E×F)) (orig:(reduceRows E F A)^2=C*(reduceRows E F A))
    (n:ℕ) (pos:0<n) (cp:C.Coprime n) (unit:(Fintype.card F).Coprime n):
    reduceRows E F (push (scale n _) A)=reduceRows E F A:=by
  have bij (j:ℕ) (h:(Fintype.card F).Coprime j):Function.Bijective (scale j F):=by
    rw [←Nat.card_eq_fintype_card] at h
    exact h.nsmul_right_bijective
  induction n using Nat.recOnMul with
  | zero=>omega
  | one=>
    have one:scale 1 (E×F)=AddMonoidHom.id _:=AddMonoidHom.ext (fun x=>one_nsmul x)
    rw [one]
    congr 1
    conv_lhs=>rw [←expand A,vector,map_sum]
    conv_rhs=>rw [←expand A,vector]
    apply sum_congr rfl;intro x _;exact push_point _ _ _
  | prime p hp=>
    let _ : Fact p.Prime:=⟨hp⟩
    apply (prime_descent C p cp A orig _).symm
    rw [scale_rows_eq _ _ (bij p unit)]
    simpa only [map_pow,map_mul,map_natCast] using congrArg (scaleRows E F p (bij p unit)) orig
  | mul a b ha hb=>
    have ca:=Nat.coprime_mul_iff_right.mp cp
    have un:=Nat.coprime_mul_iff_right.mp unit
    have pp:0<a ∧ 0<b:=⟨Nat.pos_of_mul_pos_right pos,Nat.pos_of_mul_pos_left pos⟩
    rw [scale_mul,scale_rows_eq _ a (bij a un.1),hb pp.2 ca.2 un.2,←scale_rows_eq]
    exact ha pp.1 ca.1 un.1

#print axioms hall_descent
end
end Green33FiniteDefectOne
