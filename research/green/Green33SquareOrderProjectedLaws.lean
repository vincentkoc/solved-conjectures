import Green33SquareOrderFoldedMasks
import Green33SquareOrderRoots

/-! Projection and recentering preserve nonnegativity, total mass,
and the exceptional coefficient in the square recurrence. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect Green33ReflectionRigidity Green33Multiplicity
open scoped Classical Pointwise
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]

structure Profile (G:Type) [AddCommGroup G] [Fintype G] (k:ℤ) where
  mask:Mask G
  center:G
  baseline:ℤ
  nonnegative:∀ z,0 ≤ mask.coeff z
  mass:(∑ z:G,mask.coeff z)=k
  law:mask^2+push (doubling G) mask=(k:Mask G)*pt center+(baseline:Mask G)*whole G

theorem folded_basis (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (even:D.card%2=0) (size:D.card^2=2*Fintype.card G) (φ:G→+K) (onto:Function.Surjective φ)
    (kills:∀ t:G,t+t=0 → φ t=0): Nonempty (Profile K D.card):=by
  refine ⟨⟨push φ (labels D),φ c,2*((groupFiber φ 0).card:ℤ),?_,(push_mass _ _).trans (label_total D),?_⟩⟩
  · intro z;rw [push_coeff];apply sum_nonneg;intro x _
    simp only [labels,pt,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    exact sum_nonneg (fun a _=>by split_ifs <;> norm_num)
  · simpa only [Int.cast_natCast] using quotient_law D c stable full even size φ onto kills

def Profile.project {k:ℤ} (P:Profile G k) (φ:G→+K) (onto:Function.Surjective φ):Profile K k where
  mask:=push φ P.mask
  center:=φ P.center
  baseline:=P.baseline*((groupFiber φ 0).card:ℤ)
  nonnegative:=fun z=>by rw [push_coeff];exact sum_nonneg (fun x _=>P.nonnegative x)
  mass:=(push_mass _ _).trans P.mass
  law:=by
    have h:=congrArg (push φ) P.law
    simpa only [map_add,map_pow,doubled_push,map_mul,map_intCast,pt,push_point,push_whole φ onto,
      Int.cast_mul,Int.cast_natCast,mul_assoc] using h

theorem Profile.odd_center {k:ℤ} (P:Profile G k) (odd:Odd (Fintype.card G)):
    ∃ A:Mask G,(∀ z,0≤A.coeff z) ∧ (∑ z:G,A.coeff z)=k ∧
      A^2+push (doubling G) A=(k:Mask G)+(P.baseline:Mask G)*whole G:=by
  have cp:(Nat.card G).Coprime 2:=by rwa [Nat.card_eq_fintype_card,Nat.coprime_two_right]
  obtain ⟨a,ha⟩:=cp.nsmul_right_bijective (G:=G) |>.surjective P.center
  refine ⟨P.mask*pt (-a),fun z=>by rw [shift_coeff];exact P.nonnegative _,(shift_total _ _).trans P.mass,?_⟩
  exact centered_law _ _ _ _ _ (by simpa only [two_nsmul] using ha) P.law

#print axioms folded_basis
#print axioms Profile.odd_center
end
end Green33SquareOrder
