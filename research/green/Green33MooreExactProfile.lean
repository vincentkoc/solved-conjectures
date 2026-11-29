import Green33OppositeSurplusPair

/-! At equality in the centered counting bound, every nonzero residue
has exactly one unordered sum of labels. -/
namespace Green33TopOrders
open Finset Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit Green33OddResidual
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exact_profile (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (odd:Function.Injective (fun x:G=>x+x))
    (size:2*Fintype.card G+D.card%2=D.card^2+2) :
    ∀ z:G,reps D z+diagonalReps D z=if z=0 then D.card+D.card%2 else 2 := by
  let t (z:G):=reps D z+diagonalReps D z
  let w (z:G):=if z=0 then 0 else (t z-2)/2
  have r0:reps D 0=D.card:=by rw [←card_reflectedPart,stable]
  have diag:diagonalReps D 0≤1:=by
    apply card_le_one.mpr
    intro x hx y hy
    exact odd ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have dz:diagonalReps D 0=D.card%2:=by
    have h:=paired_count_even D 0
    rw [r0] at h
    omega
  have wz:w 0=0:=by simp [w]
  have val (z:G):t z=(if z=0 then D.card+D.card%2 else 2)+2*w z:=by
    by_cases e:z=0
    · subst z;simp [t,r0,dz,wz]
    have par:=paired_count_even D z
    have lo:2≤t z:=(cover_counts_le D full z).2
    change 2∣t z at par
    simp only [w,if_neg e];omega
  have mag:(∑ z,t z)=D.card^2+D.card:=by
    have d:(∑ z,diagonalReps D z)=D.card:=by
      simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun x:G=>x+x)
    simp only [t,sum_add_distrib,sum_counts,d]
  have hbase: (∑ z:G,if z=0 then D.card+D.card%2 else 2)+2=2*Fintype.card G+D.card+D.card%2:=by
    have e: (∑ z∈univ.erase (0:G),if z=0 then D.card+D.card%2 else 2)=2*(univ.erase (0:G)).card:=by
      calc _=∑ _z∈univ.erase (0:G),2:=sum_congr rfl (fun z hz=>if_neg (ne_of_mem_erase hz))
           _=_:=by simp [mul_comm]
    have b:=sum_erase_add univ (fun z:G=>if z=0 then D.card+D.card%2 else 2) (mem_univ 0)
    rw [e,if_pos rfl] at b
    have card:=card_erase_add_one (mem_univ (0:G))
    rw [card_univ] at card
    omega
  have total:(∑ z,w z)=0:=by
    simp_rw [val] at mag
    rw [sum_add_distrib,←mul_sum] at mag
    omega
  intro z
  have le:=single_le_sum (s:=univ) (fun x _=>Nat.zero_le (w x)) (mem_univ z)
  change t z=_
  rw [val,show w z=0 by omega];omega

#print axioms exact_profile
end Green33TopOrders
