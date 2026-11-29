import Green33CrossDilationIdentity

/-! The energy of a labeled dilation on one input slice counts ordinary
differences at the image of the dilation. No injectivity condition on the
endomorphism is required. -/
namespace Green33EvenOrderDefect
open Finset Green33TailEnergy
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def labeled (A B:Finset G) (φ:G→+G) (z:G):ℕ:=
  ((A×ˢB).filter (fun p=>p.1+φ p.2=z)).card

private theorem fibers {I:Type} (D:Finset I) (f:I→G):
    (∑ z,(D.filter (fun i=>f i=z)).card)=D.card:=by
  simpa using sum_card_fiberwise_eq_card_filter D univ f

theorem labeled_mass (A B:Finset G) (φ:G→+G):(∑ z,labeled A B φ z)=A.card*B.card:=by
  simp only [labeled,fibers,card_product]

theorem labeled_energy (A B:Finset G) (φ:G→+G):
    (∑ z,(labeled A B φ z)^2)=∑ t,diffReps B t*diffReps A (φ t):=by
  let P:=A×ˢB
  let E:=(P×ˢP).filter (fun p=>p.1.1+φ p.1.2=p.2.1+φ p.2.2)
  let F (p:(G×G)×(G×G)):=p.1.1+φ p.1.2
  let H (p:(G×G)×(G×G)):=p.2.2-p.1.2
  have sums (z:G):(E.filter (fun p=>F p=z)).card=(labeled A B φ z)^2:=by
    rw [pow_two,labeled,←card_product]
    congr 1;ext p
    simp only [E,P,F,mem_filter,mem_product];grind
  let perm:((G×G)×(G×G))≃((G×G)×(G×G)):=
    {toFun:=fun p=>((p.2.2,p.1.2),(p.1.1,p.2.1)),invFun:=fun p=>((p.2.1,p.1.2),(p.2.2,p.1.1)),
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  have diffs (t:G):(E.filter (fun p=>H p=t)).card=diffReps B t*diffReps A (φ t):=by
    rw [diffReps,diffReps,←card_product]
    apply card_equiv perm
    rintro ⟨⟨a,b⟩,c,d⟩
    simp only [E,P,H,mem_filter,mem_product,perm,Equiv.coe_fn_mk]
    have eq:d-b=t → (a+φ b=c+φ d ↔ a-c=φ t):=by
      rintro rfl;rw [map_sub,sub_eq_sub_iff_add_eq_add];simp only [add_comm c (φ d)]
    grind
  calc _=∑ z,(E.filter (fun p=>F p=z)).card:=sum_congr rfl (fun z _=>(sums z).symm)
       _=E.card:=fibers E F
       _=∑ t,(E.filter (fun p=>H p=t)).card:=(fibers E H).symm
       _=_:=sum_congr rfl (fun t _=>diffs t)

#print axioms labeled_mass
#print axioms labeled_energy
end Green33EvenOrderDefect
