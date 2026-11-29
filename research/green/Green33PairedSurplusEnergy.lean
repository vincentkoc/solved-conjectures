import Green33OppositeSurplusPair

/-! The two exceptional sum sites control the mixed energy with every
test set, including a second doubling of the original basis. -/
namespace Green33FifthDeficit
open Finset Green33Multiplicity Green33ReflectionRigidity Green33DilatedProfile Green33BipartiteEnergy Green33TailEnergy
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem test_energy (D B:Finset G) (s:G) (stable:reflectedPart D 0=D)
    (profile:∀ z,reps D z+diagonalReps D z=
        (if z=0 then D.card else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    (∑ t,(mixed D B t)^2) ≤ 2*B.card^2+(D.card+4)*B.card := by
  have bnd (z:G):diffReps B z≤B.card:=by
    rw [←Green33AsymmetricGap.finish_card];exact card_filter_le _ _
  have mag:(∑ z:G,diffReps B z)=B.card^2:=by
    unfold diffReps
    simpa [pow_two] using sum_card_fiberwise_eq_card_filter (B×ˢB) univ (fun p:G×G=>p.1-p.2)
  have cap (z:G):diffReps D z≤2+(if z=0 then D.card else 0)+
      (if z=s then 2 else 0)+(if z=-s then 2 else 0):=by
    rw [shifted_diff D 0 stable,zero_add]
    have h:=profile z
    split_ifs at h ⊢ <;> omega
  have term (z:G): diffReps D z*diffReps B z≤2*diffReps B z+
      (if z=0 then D.card*B.card else 0)+(if z=s then 2*B.card else 0)+
      (if z=-s then 2*B.card else 0):=by
    have h:=Nat.mul_le_mul_right (diffReps B z) (cap z)
    have b:=bnd z
    have m:=Nat.mul_le_mul_left D.card b
    split_ifs at h ⊢ <;> nlinarith only [h,b,m]
  rw [←mixed_energy]
  apply (sum_le_sum (s:=univ) (fun z _=>term z)).trans_eq
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,←mul_sum,mag]
  ring

#print axioms test_energy
end Green33FifthDeficit
