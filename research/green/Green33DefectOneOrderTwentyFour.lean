import Green33PairedCountParity
import Green33OddResidualMass
import Green33FiniteDefectReflection

/-! A seven-label basis at order twenty-four has a full reflection.
At a five-representation centre the forced diagonal exhausts too
much of the moment budget. A six-representation centre costs too much
in the one-hole centered moment. -/
namespace Green33FiniteDefectOne
open Finset Green33Multiplicity Green33TailEnergy Green33ReflectionRigidity Green33OddResidual
open Green33BipartiteEnergy Green33AsymmetricGap Green33FifthDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem seven_reflection (D:Finset G) (card:D.card=7) (order:Fintype.card G=24)
    (full:D+D=univ):∃ c:G,reflectedPart D c=D:=by
  obtain ⟨c,_,maximal⟩:=exists_max_image univ (reps D) univ_nonempty
  have cap (s:G):reps D s≤reps D c:=maximal s (mem_univ _)
  have five:5≤reps D c:=by
    by_contra! low
    have raw:=cap_surplus D full 4 (fun s=>(cap s).trans (by omega))
    norm_num [card,order] at raw
  have six:6≤reps D c:=by
    by_contra! low
    have peak:reps D c=5:=by omega
    have pos:1≤diagonalReps D c:=by have h:=paired_count_even D c;rw [peak] at h;omega
    have point (s:G):
        ((reps D s:ℝ)-1)*(reps D s-2:ℝ)+(if s=c then 4 else 0)≤4*((reps D s:ℝ)+diagonalReps D s-2):=by
      by_cases e:s=c
      · subst s;rw [peak,if_pos rfl];have h:1≤(diagonalReps D c:ℝ):=by exact_mod_cast pos
        norm_num;linarith
      rw [if_neg e,add_zero]
      have box:reps D s≤5:=by have h:=cap s;omega
      have hp:=cover_counts_le D full s
      let a:=reps D s
      have le:a≤5:=box
      have min:0<a:=hp.1
      have diag:2≤a+diagonalReps D s:=hp.2
      change ((a:ℝ)-1)*(a-2:ℝ)≤4*((a:ℝ)+diagonalReps D s-2)
      have dr:(2:ℝ)≤a+(diagonalReps D s:ℝ):=by exact_mod_cast diag
      have dn:(0:ℝ)≤diagonalReps D s:=by positivity
      interval_cases a <;> norm_num at dr ⊢ <;> linarith
    have g:=sum_le_sum (s:=univ) (fun s _=>point s)
    have r:(∑ s:G,(reps D s:ℝ))=49:=by exact_mod_cast (sum_counts D).trans (by rw [card];decide)
    have d0:(∑ s:G,diagonalReps D s)=D.card:=by
      simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun x:G=>x+x)
    have d:(∑ s:G,(diagonalReps D s:ℝ))=7:=by exact_mod_cast d0.trans card
    simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,r,d,order] at g
    have floor:=polynomial_floor D
    rw [card] at floor
    simp at g
    norm_num at floor g
    linarith only [floor,g]
  have up:reps D c≤7:=by rw [←card,←card_reflectedPart];exact card_filter_le ..
  by_cases top:reps D c=7
  · exact ⟨c,eq_of_subset_of_card_le (filter_subset ..) (by rw [card_reflectedPart,card,top])⟩
  have h6:reps D c=6:=by omega
  have one:unpaired D c=1:=by have h:=missing_balance D c;omega
  have dif (t:G) (_:t≠0):diffReps D t≤7:=(finish_card D t).symm.le.trans ((card_filter_le ..).trans card.le)
  have h:=centered_cost D full c 7 dif
  have charge:=tail_charge D
  rw [full,card_univ,order,card] at charge
  have sm:(tail D:ℝ)≤8:=by exact_mod_cast (show tail D≤8 by omega)
  norm_num [one,h6,card,moment] at h
  linarith

#print axioms seven_reflection
end Green33FiniteDefectOne
