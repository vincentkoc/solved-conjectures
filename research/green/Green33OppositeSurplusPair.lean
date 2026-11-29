import Green33PairedCountParity
import Green33DilatedErrorWeights

/-! At squared deficit two, all extra noncentral representations of
a centered basis come from a single opposite pair of sum residues. -/
namespace Green33FifthDeficit
open Finset Green33Multiplicity Green33ReflectionRigidity Green33OddResidual
open scoped Classical Pointwise

variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

private theorem paired_mass_two (w:G→ℕ) (zero:w 0=0) (sym:∀ x,w (-x)=w x)
    (mass:(∑ z,w z)=2) (odd:Function.Injective (fun x:G=>x+x)) :
    ∃ s:G,s≠0 ∧ s≠-s ∧ ∀ z,w z=(if z=s then 1 else 0)+(if z=-s then 1 else 0) := by
  obtain ⟨s,hs⟩:∃ s,0<w s:=by
    by_contra! none
    have all (z:G):w z=0:=Nat.eq_zero_of_le_zero (none z)
    simp [all] at mass
  have nz:s≠0:=by rintro rfl;omega
  have diff:s≠-s:=by
    intro eq
    apply nz
    apply odd
    calc s+s=s+-s:=congrArg (s+·) eq
         _=0+0:=by simp
  have se: w (-s)=w s:=sym s
  let rest:=(univ.erase s).erase (-s)
  have minus:-s∈univ.erase s:=mem_erase.mpr ⟨diff.symm,mem_univ _⟩
  have first:=sum_erase_add univ w (mem_univ s)
  have second:=sum_erase_add (univ.erase s) w minus
  have rem:(∑ z∈rest,w z)=0:=by dsimp only [rest];omega
  have value:w s=1:=by omega
  refine ⟨s,nz,diff,fun z=>?_⟩
  by_cases e:z=s
  · subst z;simp [diff,value]
  by_cases m:z=-s
  · subst z;simp [diff.symm,se,value]
  have inR:z∈rest:=by simp [rest,m,e]
  have b:=single_le_sum (s:=rest) (fun x _=>Nat.zero_le (w x)) inR
  simp only [if_neg e,if_neg m,zero_add]
  omega

/-- The displayed count includes both orders of each off-diagonal pair.
Only the two opposite exceptional sites have two unordered representations. -/
theorem paired_surplus_of_two_extras (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (odd:Function.Injective (fun x:G=>x+x))
    (size:D.card^2=2*Fintype.card G+2+D.card%2) :
    ∃ s:G,s≠0 ∧ s≠-s ∧ ∀ z,
      reps D z+diagonalReps D z=
        (if z=0 then D.card+D.card%2 else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0) := by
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
  have total:(∑ z,w z)=2:=by
    simp_rw [val] at mag
    rw [sum_add_distrib,←mul_sum] at mag
    omega
  have negD (y:G):-y∈D ↔ y∈D:=by simpa only [stable,zero_sub] using reflect_mem_iff D 0 y
  have sym (z:G):w (-z)=w z:=by simp only [w,neg_eq_zero,t,paired_count_neg D negD]
  obtain ⟨s,nz,ne,eq⟩:=paired_mass_two w wz sym total odd
  refine ⟨s,nz,ne,fun z=>?_⟩
  change t z=_
  rw [val,eq];split_ifs <;> omega

/-- At even size the center contributes exactly the basis cardinality. -/
theorem paired_surplus (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (even:2∣D.card) (odd:Function.Injective (fun x:G=>x+x))
    (size:D.card^2=2*Fintype.card G+2) :
    ∃ s:G,s≠0 ∧ s≠-s ∧ ∀ z,
      reps D z+diagonalReps D z=
        (if z=0 then D.card else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0) := by
  have parity:D.card%2=0:=by omega
  simpa only [parity,add_zero] using
    paired_surplus_of_two_extras D stable full odd (by simpa only [parity,add_zero] using size)

#print axioms paired_surplus_of_two_extras
#print axioms paired_surplus
end Green33FifthDeficit
