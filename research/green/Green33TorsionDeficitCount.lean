import Green33TorsionReflectionFibers

/-! A finite two-torsion bound for reflected ordinary bases. -/
namespace Green33TorsionDeficit
open Finset Green33ReflectionRigidity Green33OddResidual Green33Multiplicity
open scoped Pointwise Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def twoTorsion (G:Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]:Finset G:=
  univ.filter (fun x:G=>x+x=0)

private theorem torsion_translate (c:G) :
    (univ.filter (fun s:G=>s+s=c+c)).card=(twoTorsion G).card := by
  apply card_bij' (fun s _=>s-c) (fun t _=>t+c)
  · intro s hs;have eq:=(mem_filter.mp hs).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    calc s-c+(s-c)=(s+s)-(c+c):=by abel
         _=0:=sub_eq_zero.mpr eq
  · intro t ht;have eq:=(mem_filter.mp ht).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    calc t+c+(t+c)=(t+t)+(c+c):=by abel
         _=c+c:=by rw [eq,zero_add]
  · intros;abel
  · intros;abel

omit [Fintype G] in
private theorem center_fixed (A:Finset G) (c:G):reps (fixed A c) c=(fixed A c).card:=by
  rw [←card_reflectedPart]
  have same:reflectedPart (fixed A c) c=fixed A c:=by
    ext a
    constructor
    · exact fun h=>(mem_filter.mp h).1
    intro h;have eq:=(mem_filter.mp h).2
    have val:c-a=a:=by rw [←eq];abel
    exact mem_filter.mpr ⟨h,by rwa [val]⟩
  rw [same]

/-- If m points of a full basis are fixed by its reflection, the order
and the entire subgroup killed by two satisfy a joint bound. -/
theorem reflected_torsion (A:Finset G) (c:G) (stable:reflectedPart A c=A) (full:A+A=univ) :
    2*Fintype.card G+2*(twoTorsion G).card+2*(fixed A c).card≤A.card^2+(fixed A c).card^2+4 := by
  let F:=fixed A c
  have atC:reps A c=A.card:=by rw [←card_reflectedPart,stable]
  have diag:∑ s:G,diagonalReps A s=A.card:=by
    simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter A (univ:Finset G) (fun a=>a+a)
  have each (s:G) (_:s∈univ):2+(if s+s=c+c then 2 else 0)+(if s=c then A.card+2*F.card else 0) ≤
      reps A s+diagonalReps A s+reps F s+(if s=c then 4 else 0):=by
    have cover:s∈A+A:=full ▸ mem_univ s
    by_cases same:s=c
    · subst s
      have fc:reps F c=F.card:=center_fixed A c
      have dc:diagonalReps A c=F.card:=rfl
      simp only [ite_true,atC,fc,dc];omega
    by_cases tors:s+s=c+c
    · simpa only [if_pos tors,if_neg same,Nat.add_zero] using self_reflecting_fiber A c s stable tors same cover
    have base:=ordinary_covered A cover
    simp only [if_neg tors,if_neg same,Nat.add_zero];omega
  have total:=sum_le_sum each
  have hits:(∑ s:G,if s+s=c+c then 2 else 0)=2*(twoTorsion G).card:=by
    rw [←sum_filter,sum_const,torsion_translate];simp [Nat.mul_comm]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_ite_eq',mem_univ,if_true,sum_counts,diag,hits] at total
  change 2*Fintype.card G+2*(twoTorsion G).card+2*F.card≤A.card^2+F.card^2+4
  omega

/-- The central fiber alone charges every fixed point to the discrepancy. -/
theorem fixed_budget (A:Finset G) (c:G) (stable:reflectedPart A c=A) (full:A+A=univ) :
    2*Fintype.card G+(fixed A c).card≤A.card^2+2 := by
  have atC:reps A c=A.card:=by rw [←card_reflectedPart,stable]
  have diag:∑ s:G,diagonalReps A s=A.card:=by
    simpa [diagonalReps] using sum_card_fiberwise_eq_card_filter A (univ:Finset G) (fun a=>a+a)
  have each (s:G) (_:s∈univ):2+(if s=c then A.card+(fixed A c).card else 0)≤
      reps A s+diagonalReps A s+(if s=c then 2 else 0):=by
    by_cases same:s=c
    · subst s;have dc:diagonalReps A c=(fixed A c).card:=rfl
      simp only [ite_true,atC,dc];omega
    simpa only [if_neg same,Nat.add_zero] using ordinary_covered A (full ▸ mem_univ s)
  have total:=sum_le_sum each
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_ite_eq',mem_univ,if_true,sum_counts,diag] at total
  omega

#print axioms reflected_torsion
#print axioms fixed_budget
end Green33TorsionDeficit
