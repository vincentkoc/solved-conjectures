import Green33SixTranslateResidues
import Green33SecondFourthCorrelation

/-! A fourth-dilation energy bound from the exact two-surplus profile.
The reflection center can carry a diagonal in either parity. -/
namespace Green33CrossDilation
open Finset Green33FifthDeficit Green33Multiplicity Green33ReflectionRigidity Green33DilatedProfile Green33BipartiteEnergy Green33TailEnergy
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem opposite_test_energy (D B:Finset G) (s:G) (e:ℕ) (stable:reflectedPart D 0=D)
    (prof:∀ z,reps D z+diagonalReps D z=
      (if z=0 then D.card+e else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    (∑ t,(mixed D B t)^2)≤2*B.card^2+(D.card+4)*B.card := by
  have absolute (A:Finset G) (z:G):diffReps A z≤A.card:=by
    rw [←Green33AsymmetricGap.finish_card];exact card_filter_le _ _
  have mass:(∑ z:G,diffReps B z)=B.card^2:=by
    unfold diffReps
    simpa [pow_two] using sum_card_fiberwise_eq_card_filter (B×ˢB) univ (fun p:G×G=>p.1-p.2)
  have bound (z:G):diffReps D z≤2+(if z=0 then D.card else 0)+(if z=s then 2 else 0)+(if z=-s then 2 else 0):=by
    by_cases zero:z=0
    · have h:=absolute D z;rw [if_pos zero];omega
    have h:=prof z
    rw [if_neg zero] at h ⊢
    rw [shifted_diff D 0 stable,zero_add];split_ifs at h ⊢ <;> omega
  have each (z:G):diffReps D z*diffReps B z≤2*diffReps B z+
      (if z=0 then D.card*B.card else 0)+(if z=s then 2*B.card else 0)+(if z=-s then 2*B.card else 0):=by
    have h:=Nat.mul_le_mul_right (diffReps B z) (bound z)
    have b:=absolute B z
    have c:=Nat.mul_le_mul_left D.card b
    split_ifs at h ⊢ <;> nlinarith only [h,b,c]
  rw [←mixed_energy]
  apply (sum_le_sum (s:=univ) (fun z _=>each z)).trans_eq
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,←mul_sum,mass];ring

#print axioms opposite_test_energy
end Green33CrossDilation
