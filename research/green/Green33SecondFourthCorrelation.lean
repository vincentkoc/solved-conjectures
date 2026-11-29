import Green33CrossDilationBudget
import Green33FifthMaskTransport

/-! When doubling is invertible, the other two labels in the mixed
correlation have the ordinary second-dilation histogram, up to permutation. -/
namespace Green33CrossDilation
open Finset Green33DilatedProfile Green33FifthDeficit Green33ReflectionRigidity Green33BipartiteEnergy
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev twice (x:G):G:=x+x
abbrev fourfold (x:G):G:=twice (twice x)

omit [Fintype G] in
theorem double_count (D:Finset G) (z:G):slopeCount D twice z=dilated D z:=by
  rw [dilated_input_card]
  apply card_bij (fun p _=>p.2)
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab,eq⟩:=mem_filter.mp hp
    obtain ⟨ha,hb⟩:=mem_product.mp hab
    change a+(b+b)=z at eq
    exact mem_filter.mpr ⟨hb,by rwa [←eq,add_sub_cancel_right]⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq eq
    change b=d at eq
    subst d
    have p:= (mem_filter.mp hp).2
    have q:= (mem_filter.mp hq).2
    exact Prod.ext (add_right_cancel (p.trans q.symm)) rfl
  · intro b hb
    obtain ⟨hb,h⟩:=mem_filter.mp hb
    exact ⟨(z-(b+b),b),mem_filter.mpr ⟨mem_product.mpr ⟨h,hb⟩,sub_add_cancel ..⟩,rfl⟩

omit [Fintype G] in
theorem fourth_count (D:Finset G) (z:G) (inj:Function.Injective (twice:G→G)) :
    slopeCount D fourfold z=mixed D (doubled (doubled D)) z:=by
  simp only [mixed,slopeCount,card_filter,sum_product,doubled,sum_image inj.injOn,fourfold,twice]

omit [Fintype G] in
theorem mixed_difference_at_double (D:Finset G) (v:G) (st:reflectedPart D 0=D)
    (inj:Function.Injective (twice:G→G)) :
    slopeDiff D fourfold twice (twice v)=dilated D (-v):=by
  rw [←double_count]
  let perm:(G×G)≃(G×G):=
    {toFun:=fun p=>(-p.1,p.2),invFun:=fun p=>(-p.1,p.2),left_inv:=by intro p;simp,
     right_inv:=by intro p;simp}
  apply card_equiv perm
  rintro ⟨a,b⟩
  have mem:-a∈D ↔ a∈D:=by simpa only [st,zero_sub] using reflect_mem_iff D 0 a
  have iff:twice a-fourfold b=twice v ↔ -a+twice b= -v:=by
    rw [show twice a-fourfold b=twice (a-twice b) by dsimp [twice,fourfold];abel,inj.eq_iff]
    constructor <;> intro h <;> abel_nf at * <;> grind
  simp only [mem_filter,mem_product,perm,Equiv.coe_fn_mk,mem,iff]

theorem second_fourth_cross (D:Finset G) (v:G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (bij:Function.Bijective (twice:G→G)) (H M:ℕ) (bd:D.card^2≤2*Fintype.card G+H)
    (cap:∀ t,dilated D t≤M) :
    |(∑ z:G,(mixed D (doubled (doubled D)) (z+v):ℝ)*dilated D z)-2*(D.card:ℝ)^2| ≤
      (M:ℝ)*(2*D.card+H+4) := by
  have other (t:G):slopeDiff D fourfold twice t≤M:=by
    obtain ⟨a,rfl⟩:=bij.2 t
    rw [mixed_difference_at_double D a st bij.1];exact cap _
  simpa only [double_count,fourth_count D _ bij.1] using cross_budget D fourfold twice 0 v st full H M bd other

#print axioms double_count
#print axioms fourth_count
#print axioms mixed_difference_at_double
#print axioms second_fourth_cross
end Green33CrossDilation
