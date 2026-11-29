import Green33EvenOrderSurplusProfile
import Green33SquareOrderFoldedMasks

/-! The defect-one square law becomes exact in any quotient killing the
exceptional involution. With four elements of two-torsion it already
holds in the original group. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33Multiplicity Green33ReflectionRigidity Green33EvenOrderDefect
open Green33TorsionDeficit
open scoped Classical Pointwise
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem centered_mask (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (odd:D.card%2=1) (size:D.card^2=2*Fintype.card G+1):
    ∃ s:G,s+s=0 ∧ ∃ a b:ℤ,a+b=(D.card:ℤ)+1 ∧ ((twoTorsion G).card=4 → b=0) ∧
    (labels D)^2+push (doubling G) (labels D)=
      (2:Mask G)*whole G+(a:Mask G)+(b:Mask G)*pt s:=by
  obtain ⟨kind,tors,s,pair,_,count⟩:=one_surplus_profile D stable full odd size
  let u:ℤ:=diagonalReps D 0
  refine ⟨s,pair,D.card+u-2,3-u,by ring,?_,?_⟩
  · intro four
    have h:diagonalReps D 0=3:=by omega
    simp [u,h]
  ext z
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,labels_sq,labels_double]
  rw [show (2:Mask G)=((2:ℤ):Mask G) by norm_num,scalar_coeff,scalar_coeff]
  simp only [whole,vector_coeff,mul_one,pt,AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Int.cast_id]
  have h:=congrArg (fun n:ℕ=>(n:ℤ)) (count z)
  have sub:((3-diagonalReps D 0:ℕ):ℤ)=3-u:=by
    dsimp only [u];rw [Nat.cast_sub (by omega :diagonalReps D 0≤3)];norm_num
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat,sub] at h
  dsimp only [u] at *
  by_cases zc:z=0 <;> by_cases zs:z=s
  · simp only [if_pos zc,if_pos zs] at h
    simp only [if_pos zc.symm,if_pos zs.symm,mul_one];linarith only [h]
  · simp only [if_pos zc,if_neg zs] at h
    simp only [if_pos zc.symm,if_neg (Ne.symm zs),mul_zero];linarith only [h]
  · simp only [if_neg zc,if_pos zs] at h
    simp only [if_neg (Ne.symm zc),if_pos zs.symm,mul_one];linarith only [h]
  · simp only [if_neg zc,if_neg zs] at h
    simp only [if_neg (Ne.symm zc),if_neg (Ne.symm zs),mul_zero];linarith only [h]

theorem centered_projection (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (odd:D.card%2=1) (size:D.card^2=2*Fintype.card G+1) (φ:G→+K) (onto:Function.Surjective φ)
    (kill:(twoTorsion G).card=4 ∨ ∀ x:G,x+x=0 → φ x=0):
    let A:=push φ (labels D)
    A^2+push (doubling K) A=(((D.card:ℤ)+1:ℤ):Mask K)+
      ((2*((groupFiber φ 0).card:ℤ):ℤ):Mask K)*whole K:=by
  obtain ⟨s,pair,a,b,ab,four,h⟩:=centered_mask D stable full odd size
  have eq:=congrArg (push φ) h
  dsimp only
  simp only [map_add,map_mul,map_pow,map_intCast,map_ofNat,doubled_push,push_whole φ onto,pt,push_point] at eq
  rw [eq,←ab,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  rcases kill with big|small
  · simp [four big];ring
  · rw [small s pair,show (AddMonoidAlgebra.single (0:K) (1:ℤ):Mask K)=1 from rfl]
    ring

#print axioms centered_mask
#print axioms centered_projection
end
end Green33FiniteDefectOne
