import Green33SquareOrderMaskQuotients

/-! The Frobenius congruence for an integral abelian group ring,
with divisibility in the ring before taking further quotients. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def scale (n:ℕ) (G:Type) [AddCommGroup G]:G→+G:=n • AddMonoidHom.id G

theorem scale_eval (n:ℕ) (x:G):scale n G x=n • x:=rfl

theorem integral_frobenius (A:Mask G) (p:ℕ) [Fact p.Prime]:
    (p:Mask G)∣A^p-push (scale p G) A:=by
  let W:=AddMonoidAlgebra (ZMod p) G
  let red:Mask G→+*W:=AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p))
  let _ : CharP W p:=charP_of_injective_algebraMap (algebraMap (ZMod p) W).injective p
  have form:red A=∑ x:G,AddMonoidAlgebra.single x (A.coeff x:ZMod p):=by
    conv_lhs=>rw [←expand A,vector,map_sum]
    apply sum_congr rfl;intro x _
    exact AddMonoidAlgebra.mapRingHom_single ..
  have powers:red (A^p)=∑ x:G,AddMonoidAlgebra.single (p • x) (A.coeff x:ZMod p):=by
    rw [map_pow,form,sum_pow_char]
    apply sum_congr rfl;intro x _
    rw [AddMonoidAlgebra.single_pow,ZMod.pow_card]
  have scales:red (push (scale p G) A)=∑ x:G,AddMonoidAlgebra.single (p • x) (A.coeff x:ZMod p):=by
    conv_lhs=>rw [←expand A,vector,map_sum,map_sum]
    apply sum_congr rfl;intro x _
    rw [push_point,scale_eval]
    exact AddMonoidAlgebra.mapRingHom_single ..
  let X:=A^p-push (scale p G) A
  have h:red X=0:=by dsimp only [X];rw [map_sub,powers,scales,sub_self]
  have dv (z:G):(p:ℤ)∣X.coeff z:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    exact (AddMonoidAlgebra.coeff_mapRingHom (Int.castRingHom (ZMod p)) X z).symm.trans
      (congrArg (fun V:W=>V.coeff z) h)
  refine ⟨vector (fun z=>X.coeff z/p),?_⟩
  change X=_
  ext z
  rw [show (p:Mask G)=((p:ℤ):Mask G) by simp,scalar_coeff,vector_coeff,Int.mul_ediv_cancel' (dv z)]

#print axioms integral_frobenius
end
end Green33FiniteDefectOne
