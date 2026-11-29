import Green33DefectOneCosetTiles
import Green33DefectOneCoprimeProduct

/-! The mixed tilings vanish in the quotient by constant rows even
when either one or both factors are doubled. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {G E F:Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup F]
    [Fintype G] [Fintype E] [Fintype F] [DecidableEq G] [DecidableEq E] [DecidableEq F]

theorem flat_twice (M:Mask (E×F)) (c:ℕ) (law:2*M=(c:Mask (E×F))*whole _):reduceRows E F M=0:=by
  apply (reduced_zero_iff _).mpr
  have row (z:E×F):M.coeff z+M.coeff z=c:=by
    have h:=congrArg (fun X:Mask (E×F)=>X.coeff z) law
    simpa only [two_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,show (c:Mask (E×F))=((c:ℤ):Mask (E×F)) by simp,
      scalar_coeff,whole,vector_coeff,mul_one] using h
  intro e s t;have h:=row (e,s);have j:=row (e,t);omega

theorem double_bijective {K:Type} [AddCommGroup K] [Fintype K] (odd:Odd (Fintype.card K)):
    Function.Bijective (doubling K):=by
  have cp:(Nat.card K).Coprime 2:=by rwa [Nat.card_eq_fintype_card,Nat.coprime_two_right]
  change Function.Bijective (fun x:K=>x+x)
  simpa only [two_nsmul] using cp.nsmul_right_bijective (G:=K)

theorem doubled_uniform {K:Type} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (M:Mask K) (odd:Odd (Fintype.card K)) (constant:∀ x y:K,M.coeff x=M.coeff y):
    ∀ x y:K,(push (doubling K) M).coeff x=(push (doubling K) M).coeff y:=by
  have flat:M=(M.coeff 0:Mask K)*whole K:=by
    ext z;rw [scalar_coeff,whole,vector_coeff,mul_one];exact constant z 0
  have h:=push_whole (doubling K) (double_bijective odd).surjective
  intro x y
  calc _=(push (doubling K) ((M.coeff 0:Mask K)*whole K)).coeff x:=congrArg (fun T:Mask K=>(push (doubling K) T).coeff x) flat
       _=(push (doubling K) ((M.coeff 0:Mask K)*whole K)).coeff y:=by
         rw [map_mul,map_intCast,h,←mul_assoc,←Int.cast_natCast ((groupFiber (doubling K) 0).card),←Int.cast_mul,scalar_coeff,scalar_coeff,whole,vector_coeff,vector_coeff]
       _=_:=congrArg (fun T:Mask K=>(push (doubling K) T).coeff y) flat.symm

theorem mixed_projection (π:G→+ZMod 2) (sur:Function.Surjective π) (φ:G→+(E×F)) (onto:Function.Surjective φ)
    (odd:Odd (Fintype.card (E×F))) (X Y:Mask G) (a b:ℕ) (ap:0<a) (bp:0<b)
    (ax:total X=a) (by':total Y=b) (px:∀ z,0≤X.coeff z) (py:∀ z,0≤Y.coeff z)
    (tile:X*Y=labels (groupFiber π 1)):
    let A:=push φ X
    let B:=push φ Y
    let U:=push (doubling _) A
    let V:=push (doubling _) B
    reduceRows E F (A*B)=0 ∧ reduceRows E F (A*V)=0 ∧
    reduceRows E F (U*B)=0 ∧ reduceRows E F (U*V)=0:=by
  dsimp only
  have orig:=half_plain π sur φ onto odd X Y tile
  have first:=half_double π sur φ onto odd X Y a ap ax px py tile
  have second:=half_double π sur φ onto odd Y X b bp by' py px (by rwa [mul_comm])
  refine ⟨flat_twice _ _ orig,flat_twice _ _ (by simpa only [mul_comm (push (doubling _) (push φ Y)) (push φ X)] using second),flat_twice _ _ first,?_⟩
  have twice:=congrArg (push (doubling (E×F))) orig
  rw [map_mul,map_ofNat,map_mul,map_mul,map_natCast,push_whole _ (double_bijective odd).surjective] at twice
  apply flat_twice _ ((groupFiber φ 0).card*(groupFiber (doubling (E×F)) 0).card)
  simpa only [Nat.cast_mul,mul_assoc] using twice

#print axioms doubled_uniform
#print axioms mixed_projection
end
end Green33FiniteDefectOne
