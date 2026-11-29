import Green33OppositeSurplusPair
import Green33TorsionDeficitCount

/-! At squared deficit one an odd centered basis has one or three
fixed points. In the former case the sole noncentral surplus is at a
nonzero involution. -/
namespace Green33EvenOrderDefect
open Finset Green33Multiplicity Green33ReflectionRigidity Green33OddResidual Green33FifthDeficit
open Green33TorsionDeficit
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem one_surplus_profile (D:Finset G) (stable:reflectedPart D 0=D) (full:D+D=univ)
    (odd:D.card%2=1) (size:D.card^2=2*Fintype.card G+1) :
    let u:=diagonalReps D 0
    (u=1 ∨ u=3) ∧ (twoTorsion G).card≤u+1 ∧
      ∃ s:G,s+s=0 ∧ (u=1 → s≠0) ∧ ∀ z,reps D z+diagonalReps D z=
        (if z=0 then D.card+u else 2)+(if z=s then 3-u else 0) := by
  let u:=diagonalReps D 0
  let t (z:G):=reps D z+diagonalReps D z
  let w (z:G):=if z=0 then 0 else (t z-2)/2
  have r0:reps D 0=D.card:=by rw [←card_reflectedPart,stable]
  have wz:w 0=0:=by simp [w]
  have val (z:G):t z=(if z=0 then D.card+u else 2)+2*w z:=by
    by_cases e:z=0
    · subst z;simp [t,r0,u,wz]
    have par:=paired_count_even D z
    have lo:2≤t z:=(cover_counts_le D full z).2
    change 2∣t z at par
    simp only [w,if_neg e];omega
  have mag:(∑ z,t z)=D.card^2+D.card:=by
    have d:(∑ z,diagonalReps D z)=D.card:=by
      simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun x:G=>x+x)
    simp only [t,sum_add_distrib,sum_counts,d]
  have hbase: (∑ z:G,if z=0 then D.card+u else 2)+2=2*Fintype.card G+D.card+u:=by
    have e: (∑ z∈univ.erase (0:G),if z=0 then D.card+u else 2)=2*(univ.erase (0:G)).card:=by
      calc _=∑ _z∈univ.erase (0:G),2:=sum_congr rfl (fun z hz=>if_neg (ne_of_mem_erase hz))
           _=_:=by simp [mul_comm]
    have b:=sum_erase_add univ (fun z:G=>if z=0 then D.card+u else 2) (mem_univ 0)
    rw [e,if_pos rfl] at b
    have card:=card_erase_add_one (mem_univ (0:G))
    rw [card_univ] at card
    omega
  have total:2*(∑ z,w z)+u=3:=by
    simp_rw [val] at mag
    rw [sum_add_distrib,←mul_sum] at mag
    omega
  have par:=paired_count_even D 0
  rw [r0] at par
  change 2∣D.card+u at par
  have kind:u=1 ∨ u=3:=by omega
  have count:=reflected_torsion D 0 stable full
  change 2*Fintype.card G+2*(twoTorsion G).card+2*u≤D.card^2+u^2+4 at count
  refine ⟨kind,?_,?_⟩
  · change (twoTorsion G).card≤u+1
    rcases kind with a|a <;> rw [a] at count ⊢ <;> omega
  rcases kind with one|three
  · have sumOne:(∑ z,w z)=1:=by omega
    obtain ⟨s,hs⟩:∃ s,0<w s:=by
      by_contra! none
      have all (z:G):w z=0:=Nat.eq_zero_of_le_zero (none z)
      simp [all] at sumOne
    have erase:=sum_erase_add univ w (mem_univ s)
    have single (z:G) (ne:z≠s):w z=0:=by
      have b:=single_le_sum (s:=univ.erase s) (fun i _=>Nat.zero_le (w i)) (mem_erase.mpr ⟨ne,mem_univ z⟩)
      omega
    have negD (y:G):-y∈D ↔ y∈D:=by simpa only [stable,zero_sub] using reflect_mem_iff D 0 y
    have sym:w (-s)=w s:=by simp only [w,neg_eq_zero,t,paired_count_neg D negD]
    have fixedS:-s=s:=by by_contra ne;have:=single (-s) ne;omega
    refine ⟨s,by calc s+s = -s+s := congrArg (·+s) fixedS.symm
                   _ = 0 := neg_add_cancel s,fun _ h=>by subst s;omega,fun z=>?_⟩
    change t z=(if z=0 then D.card+u else 2)+(if z=s then 3-u else 0)
    rw [val];by_cases eq:z=s
    · subst z;rw [if_pos rfl,one];omega
    · simp [eq,single z eq]
  · refine ⟨0,zero_add _,by omega,fun z=>?_⟩
    have b:=single_le_sum (s:=univ) (fun i _=>Nat.zero_le (w i)) (mem_univ z)
    change t z=(if z=0 then D.card+u else 2)+(if z=0 then 3-u else 0)
    rw [val,three];split_ifs <;> omega

#print axioms one_surplus_profile
end Green33EvenOrderDefect
