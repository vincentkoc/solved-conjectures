import Green33DefectOneFiberReduction
import Green33DefectOneIntegralFrobenius

/-! A dilation induces an endomorphism of the fibre quotient whenever
it permutes the second coordinate. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {E F:Type} [AddCommGroup E] [AddCommGroup F] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]

def scaleRows (E F:Type) [AddCommGroup E] [AddCommGroup F] [Fintype F]
    (n:ℕ) (bij:Function.Bijective (scale n F)):FiberRing E F→+*FiberRing E F:=
  (AddMonoidAlgebra.mapDomainRingHom (Reduced F) (scale n E)).comp
    (AddMonoidAlgebra.mapRingHom E (reducedMove (AddEquiv.ofBijective (scale n F) bij)).toRingHom)

theorem reduce_single (x:E×F) (v:ℤ):reduceRows E F (AddMonoidAlgebra.single x v)=
    AddMonoidAlgebra.single x.1 (Ideal.Quotient.mk (flatIdeal F) (AddMonoidAlgebra.single x.2 v)):=by
  rcases x with ⟨a,b⟩
  change (AddMonoidAlgebra.mapRingHom E (Ideal.Quotient.mk (flatIdeal F))) (AddMonoidAlgebra.curryRingEquiv (AddMonoidAlgebra.single (a,b) v))=_
  rw [AddMonoidAlgebra.curryRingEquiv_single,AddMonoidAlgebra.mapRingHom_single]

theorem scale_rows_eq (A:Mask (E×F)) (n:ℕ) (bij:Function.Bijective (scale n F)):
    reduceRows E F (push (scale n _) A)=scaleRows E F n bij (reduceRows E F A):=by
  rw [←expand A,vector,map_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  rw [push_point,reduce_single,reduce_single]
  have single (v:Reduced F):(AddMonoidAlgebra.mapDomainRingHom (Reduced F) (scale n E)) (AddMonoidAlgebra.single a v)=AddMonoidAlgebra.single (n • a) v:=AddMonoidAlgebra.mapDomain_single ..
  simp only [scaleRows,RingHom.comp_apply,AddMonoidAlgebra.mapRingHom_single,single]
  apply congrArg (AddMonoidAlgebra.single (n • a))
  change Ideal.Quotient.mk (flatIdeal F) (AddMonoidAlgebra.single (n • b) _)=
    Ideal.Quotient.mk (flatIdeal F) (move (AddEquiv.ofBijective (scale n F) bij) (AddMonoidAlgebra.single b _))
  simp only [move,AddMonoidAlgebra.mapDomainRingEquiv_single]
  rfl

#print axioms scale_rows_eq
end
end Green33FiniteDefectOne
