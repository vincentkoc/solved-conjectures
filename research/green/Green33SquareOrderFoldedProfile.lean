import Green33EvenOrderSurplusProfile

/-! At exact even square budget the entire surplus outside the
reflection centre is a single pair on the same doubling fibre. -/
namespace Green33SquareOrder
open Finset Green33Multiplicity Green33ReflectionRigidity Green33OddResidual Green33FifthDeficit
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem reflection_counts (D:Finset G) (c:G) (stable:reflectedPart D c=D) (z:G):
    reps D (c+c-z)+diagonalReps D (c+c-z)=reps D z+diagonalReps D z:=by
  have sym (x:G):c-x∈D ↔ x∈D:=by simpa only [stable] using reflect_mem_iff D c x
  let e:G≃G:={toFun:=fun x=>c-x,invFun:=fun x=>c-x,left_inv:=fun x=>sub_sub_cancel c x,right_inv:=fun x=>sub_sub_cancel c x}
  congr 1
  · apply card_equiv (e.prodCongr e)
    rintro ⟨a,b⟩
    simp only [e,Equiv.prodCongr_apply,Prod.map_apply,Equiv.coe_fn_mk,mem_filter,mem_product,sym]
    have h:a+b=c+c-z ↔ c-a+(c-b)=z:=by constructor <;> intro v <;> abel_nf at * <;> grind
    simp only [h]
  · apply card_equiv e
    intro x
    simp only [e,Equiv.coe_fn_mk,mem_filter,sym]
    have h:x+x=c+c-z ↔ c-x+(c-x)=z:=by constructor <;> intro v <;> abel_nf at * <;> grind
    simp only [h]

theorem folded_profile (D:Finset G) (c:G) (stable:reflectedPart D c=D) (full:D+D=univ)
    (even:D.card%2=0) (size:D.card^2=2*Fintype.card G):
    diagonalReps D c≤2 ∧ ∃ s:G,s+s=c+c ∧ ∀ z,reps D z+diagonalReps D z=
      (if z=c then D.card+diagonalReps D c else 2)+(if z=s then 2-diagonalReps D c else 0):=by
  let u:=diagonalReps D c
  let t (z:G):=reps D z+diagonalReps D z
  let w (z:G):=if z=c then 0 else (t z-2)/2
  have r0:reps D c=D.card:=by rw [←card_reflectedPart,stable]
  have wz:w c=0:=by simp [w]
  have val (z:G):t z=(if z=c then D.card+u else 2)+2*w z:=by
    by_cases e:z=c
    · subst z;simp [t,r0,u,wz]
    have par:=paired_count_even D z
    have lo:2≤t z:=(cover_counts_le D full z).2
    change 2∣t z at par
    simp only [w,if_neg e];omega
  have mag:(∑ z,t z)=D.card^2+D.card:=by
    have d:(∑ z,diagonalReps D z)=D.card:=by
      simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter D univ (fun x:G=>x+x)
    simp only [t,sum_add_distrib,sum_counts,d]
  have hbase: (∑ z:G,if z=c then D.card+u else 2)+2=2*Fintype.card G+D.card+u:=by
    have e: (∑ z∈univ.erase c,if z=c then D.card+u else 2)=2*(univ.erase c).card:=by
      calc _=∑ _z∈univ.erase c,2:=sum_congr rfl (fun z hz=>if_neg (ne_of_mem_erase hz))
           _=_:=by simp [mul_comm]
    have b:=sum_erase_add univ (fun z:G=>if z=c then D.card+u else 2) (mem_univ c)
    rw [e,if_pos rfl] at b
    have card:=card_erase_add_one (mem_univ c)
    rw [card_univ] at card
    omega
  have total:2*(∑ z,w z)+u=2:=by
    simp_rw [val] at mag
    rw [sum_add_distrib,←mul_sum] at mag
    omega
  have par:=paired_count_even D c
  rw [r0] at par
  change 2∣D.card+u at par
  have kind:u=0 ∨ u=2:=by omega
  refine ⟨by change u≤2;omega,?_⟩
  rcases kind with zero|two
  · have sumOne:(∑ z,w z)=1:=by omega
    obtain ⟨s,hs⟩:∃ s,0<w s:=by
      by_contra! none
      have all (z:G):w z=0:=Nat.eq_zero_of_le_zero (none z)
      simp [all] at sumOne
    have erase:=sum_erase_add univ w (mem_univ s)
    have single (z:G) (ne:z≠s):w z=0:=by
      have b:=single_le_sum (s:=univ.erase s) (fun i _=>Nat.zero_le (w i)) (mem_erase.mpr ⟨ne,mem_univ z⟩)
      omega
    have sym:w (c+c-s)=w s:=by
      have test:c+c-s=c ↔ s=c:=by constructor <;> intro h <;> abel_nf at * <;> grind
      simp only [w,test,t,reflection_counts D c stable]
    have fixedS:c+c-s=s:=by by_contra ne;have:=single _ ne;omega
    refine ⟨s,by rw [sub_eq_iff_eq_add] at fixedS;exact fixedS.symm,fun z=>?_⟩
    change t z=(if z=c then D.card+u else 2)+(if z=s then 2-u else 0)
    rw [val];by_cases eq:z=s
    · subst z;rw [if_pos rfl,zero];omega
    · simp [eq,single z eq]
  · refine ⟨c,rfl,fun z=>?_⟩
    have b:=single_le_sum (s:=univ) (fun i _=>Nat.zero_le (w i)) (mem_univ z)
    change t z=(if z=c then D.card+u else 2)+(if z=c then 2-u else 0)
    rw [val,two];split_ifs <;> omega


#print axioms reflection_counts
#print axioms folded_profile
end Green33SquareOrder
