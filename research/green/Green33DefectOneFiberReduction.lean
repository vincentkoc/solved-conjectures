import Green33SquareOrderMaskAutomorphisms
import Green33SquareOrderMaskQuotients

/-! Quotient the group ring on a product by masks constant on each
second-coordinate fibre. The integral quotient is separated at every prime. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {E F:Type} [AddCommGroup E] [AddCommGroup F] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq F]

abbrev FiberRing (E F:Type) [AddCommGroup E] [AddCommGroup F] [Fintype F]:=
  AddMonoidAlgebra (Reduced F) E

def reduceRows (E F:Type) [AddCommGroup E] [AddCommGroup F] [Fintype F]:
    Mask (E×F)→+*FiberRing E F:=
  (AddMonoidAlgebra.mapRingHom E (Ideal.Quotient.mk (flatIdeal F))).comp AddMonoidAlgebra.curryRingEquiv.toRingHom

omit [Fintype E] [DecidableEq E] in
theorem reduced_coeff (A:Mask (E×F)) (e:E):
    (reduceRows E F A).coeff e=Ideal.Quotient.mk (flatIdeal F) (vector (fun f:F=>A.coeff (e,f))):=by
  change ((AddMonoidAlgebra.mapRingHom E (Ideal.Quotient.mk (flatIdeal F))) (AddMonoidAlgebra.curryRingEquiv A)).coeff e=_
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  congr 1
  ext z
  rw [vector_coeff]
  rfl

theorem reduced_zero_iff (A:Mask (E×F)):
    reduceRows E F A=0 ↔ ∀ (e:E) (u v:F),A.coeff (e,u)=A.coeff (e,v):=by
  constructor
  · intro h e u v
    have z:=congrArg (fun x:FiberRing E F=>x.coeff e) h
    rw [reduced_coeff] at z
    simpa only [vector_coeff] using equal_gap _ z u v
  intro uniform
  ext e
  rw [reduced_coeff]
  have flat:vector (fun f:F=>A.coeff (e,f))=(A.coeff (e,0):Mask F)*whole F:=by
    ext z;rw [vector_coeff,scalar_coeff,whole,vector_coeff,mul_one];exact uniform e z 0
  rw [flat,map_mul,whole_zero,mul_zero]
  rfl

theorem separated_reduced (p:ℕ) (hp:2≤p) (x:Reduced F) (div:∀ n:ℕ,(p:Reduced F)^n∣x):x=0:=by
  obtain ⟨A,rfl⟩:=Ideal.Quotient.mk_surjective x
  have eq (z:F):A.coeff z=A.coeff 0:=by
    apply sub_eq_zero.mp
    by_contra bad
    obtain ⟨n,miss⟩:=(Int.finiteMultiplicity_iff (a:=(p:ℤ))).mpr ⟨by simpa only [Int.natAbs_natCast] using (show p≠1 by omega),bad⟩
    exact miss (divisible_gap A ((p:ℤ)^(n+1)) (by simpa only [Int.cast_pow,Int.cast_natCast] using div (n+1)) z 0)
  have form:A=(A.coeff 0:Mask F)*whole F:=by ext z;rw [scalar_coeff,whole,vector_coeff,mul_one];exact eq z
  rw [form,map_mul,whole_zero,mul_zero]

theorem separated_rows (p:ℕ) (hp:2≤p) (X:FiberRing E F) (div:∀ n:ℕ,(p:FiberRing E F)^n∣X):X=0:=by
  ext e
  apply separated_reduced p hp
  intro n
  obtain ⟨Y,hy⟩:=div n
  refine ⟨Y.coeff e,?_⟩
  rw [hy,←Nat.cast_pow,AddMonoidAlgebra.natCast_def,AddMonoidAlgebra.coeff_single_mul_apply,Nat.cast_pow]
  simp

#print axioms reduced_zero_iff
#print axioms separated_rows
end
end Green33FiniteDefectOne
