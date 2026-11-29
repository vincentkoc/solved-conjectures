import Green33SquareOrderFoldedProfile
import Green33SquareOrderTranslatedMasks

/-! The two exceptional sites become one in a quotient killing the
two-torsion. Its projected multiset satisfies an exact integral square law. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33Multiplicity Green33EvenOrderDefect Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem uncentered_mask (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (even:D.card%2=0) (size:D.card^2=2*Fintype.card G):
    ∃ s:G,s+s=c+c ∧ ∃ a b:ℤ,a+b=D.card ∧
    (labels D)^2+push (doubling G) (labels D)=
      (2:Mask G)*whole G+(a:Mask G)*pt c+(b:Mask G)*pt s:=by
  obtain ⟨small,s,pair,count⟩:=folded_profile D c stable full even size
  let u:ℤ:=diagonalReps D c
  refine ⟨s,pair,D.card+u-2,2-u,by ring,?_⟩
  ext z
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,labels_sq,labels_double,scalar_coeff]
  rw [show (2:Mask G)=((2:ℤ):Mask G) by norm_num,scalar_coeff]
  simp only [whole,vector_coeff,mul_one,pt,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  have h:=congrArg (fun n:ℕ=>(n:ℤ)) (count z)
  have sub:((2-diagonalReps D c:ℕ):ℤ)=2-u:=by dsimp only [u];rw [Nat.cast_sub small];norm_num
  simp only [Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat,sub] at h
  dsimp only [u] at *
  by_cases zc:z=c <;> by_cases zs:z=s
  · simp only [if_pos zc,if_pos zs] at h
    simp only [if_pos zc.symm,if_pos zs.symm,mul_one,mul_zero,Int.cast_id]
    linarith only [h]
  · simp only [if_pos zc,if_neg zs] at h
    simp only [if_pos zc.symm,if_neg (Ne.symm zs),mul_one,mul_zero,Int.cast_id]
    linarith only [h]
  · simp only [if_neg zc,if_pos zs] at h
    simp only [if_neg (Ne.symm zc),if_pos zs.symm,mul_one,mul_zero,Int.cast_id]
    linarith only [h]
  · simp only [if_neg zc,if_neg zs] at h
    simp only [if_neg (Ne.symm zc),if_neg (Ne.symm zs),mul_one,mul_zero,Int.cast_id]
    linarith only [h]

theorem quotient_law (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (even:D.card%2=0) (size:D.card^2=2*Fintype.card G) (φ:G→+K) (onto:Function.Surjective φ)
    (kills:∀ t:G,t+t=0 → φ t=0):
    let A:=push φ (labels D)
    A^2+push (doubling K) A=(D.card:Mask K)*pt (φ c)+
      ((2*((groupFiber φ 0).card:ℤ):ℤ):Mask K)*whole K:=by
  obtain ⟨s,pair,a,b,ab,f⟩:=uncentered_mask D c stable full even size
  have eq:φ s=φ c:=by
    apply sub_eq_zero.mp;rw [←map_sub]
    apply kills;rw [show s-c+(s-c)=s+s-(c+c) by abel,pair,sub_self]
  have law:=congrArg (push φ) f
  simp only [map_add,map_mul,map_intCast,map_ofNat,map_pow,doubled_push,push_whole φ onto,pt,push_point,eq] at law
  dsimp only
  rw [law,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,show (D.card:Mask K)=((a+b:ℤ):Mask K) by rw [ab];simp,Int.cast_add]
  dsimp only [pt];ring

#print axioms uncentered_mask
#print axioms quotient_law
end
end Green33SquareOrder
