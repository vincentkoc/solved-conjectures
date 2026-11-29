import Green33CrossDilationIdentity
import Green33DilatedErrorWeights

/-! A shared first input transfers a bound on the largest mixed
difference count to an estimate for the correlation of the outputs. -/
namespace Green33CrossDilation
open Finset Green33DilatedProfile Green33Multiplicity Green33TailEnergy Green33CoreSpectrum Green33ReflectionRigidity
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem difference_variation (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) :
    (∑ z:G,|(diffReps D z:ℝ)-2|)≤2*D.card+H+4 := by
  have er:=error_norm D c stable
  simp only [full,sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero] at er
  have budget:(D.card:ℝ)^2≤2*(Fintype.card G:ℝ)+H:=by exact_mod_cast bd
  have dm:(∑ z:G,diagonalReps D z)=D.card:=by
    simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun a:G=>a+a)
  have diag:(∑ z:G,(diagonalReps D z:ℝ))=D.card:=by exact_mod_cast dm
  have pt (z:G):|(reps D z:ℝ)-2|≤|signedError D c z|+(if z=c then (D.card:ℝ) else 0)+diagonalReps D z:=by
    let a:ℝ:=if z=c then D.card else 0
    have h:(reps D z:ℝ)-2=signedError D c z+a+(-(diagonalReps D z:ℝ)):=by dsimp [a,signedError];ring
    have za:0≤a:=by dsimp [a];split_ifs <;> positivity
    calc
      _=|signedError D c z+a+(-(diagonalReps D z:ℝ))|:=congrArg abs h
      _≤|signedError D c z|+|a|+|-(diagonalReps D z:ℝ)|:=
        (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      _=_:=by rw [abs_of_nonneg za,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (diagonalReps D z))]
  have tot:=sum_le_sum (s:=univ) (fun z _=>pt z)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,diag] at tot
  rw [show (∑ z:G,|(diffReps D z:ℝ)-2|)=∑ z:G,|(reps D z:ℝ)-2| from
    Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun z=>by simp [shifted_diff D c stable])]
  linarith only [tot,er,budget]

theorem cross_budget (D:Finset G) (f g:G→G) (c v:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (H M:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (cap:∀ t,slopeDiff D f g t≤M):
    |(∑ z:G,(slopeCount D f (z+v):ℝ)*slopeCount D g z)-2*(D.card:ℝ)^2|≤
      (M:ℝ)*(2*D.card+H+4) := by
  let a (t:G):ℝ:=slopeDiff D f g t
  let b (t:G):ℝ:=diffReps D (t+v)
  have cc:(∑ z:G,(slopeCount D f (z+v):ℝ)*slopeCount D g z)=∑ t:G,a t*b t:=by
    dsimp only [a,b];exact_mod_cast slope_cross D f g v
  have mass:(∑ t:G,a t)=(D.card:ℝ)^2:=by dsimp only [a];exact_mod_cast slope_mass D f g
  have vert:(∑ t:G,|b t-2|)≤2*D.card+H+4:=by
    dsimp only [b]
    rw [show (∑ t:G,|(diffReps D (t+v):ℝ)-2|)=∑ t:G,|(diffReps D t:ℝ)-2| from
      Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _=>rfl)]
    exact difference_variation D c stable full H bd
  have raw:(∑ t:G,a t*b t)-2*(D.card:ℝ)^2=∑ t:G,a t*(b t-2):=by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,mass];ring
  rw [cc,raw]
  calc
    _≤∑ t:G,|a t*(b t-2)|:=abs_sum_le_sum_abs _ _
    _≤∑ t:G,(M:ℝ)*|b t-2|:=by
      apply sum_le_sum;intro t _
      rw [abs_mul,abs_of_nonneg (show 0≤a t from Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cap t)) (abs_nonneg _)
    _≤_:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left vert (Nat.cast_nonneg _)

#print axioms difference_variation
#print axioms cross_budget
end Green33CrossDilation
