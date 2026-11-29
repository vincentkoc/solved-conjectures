import Green33TailEnergy

/-! The mixed correlation of two different labeled dilations involves
one ordinary difference profile and one mixed profile of the other two labels. -/
namespace Green33CrossDilation
open Finset Green33TailEnergy
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def slopeCount (D:Finset G) (f:G→G) (z:G):ℕ :=
  ((D×ˢD).filter (fun p=>p.1+f p.2=z)).card

def slopeDiff (D:Finset G) (f g:G→G) (z:G):ℕ :=
  ((D×ˢD).filter (fun p=>g p.1-f p.2=z)).card

omit [AddCommGroup G] in
private theorem fibers {I:Type} (S:Finset I) (f:I→G) :
    (∑ z,(S.filter (fun a=>f a=z)).card)=S.card:=by
  simpa using sum_card_fiberwise_eq_card_filter S univ f

theorem slope_cross (D:Finset G) (f g:G→G) (v:G) :
    (∑ z,slopeCount D f (z+v)*slopeCount D g z)=
      ∑ t,slopeDiff D f g t*diffReps D (t+v) := by
  let P:=D×ˢD
  let E:=(P×ˢP).filter (fun u=>u.1.1+f u.1.2=(u.2.1+g u.2.2)+v)
  let F (u:(G×G)×(G×G)):=u.2.1+g u.2.2
  let M (u:(G×G)×(G×G)):=g u.2.2-f u.1.2
  have first (z:G):(E.filter (fun u=>F u=z)).card=slopeCount D f (z+v)*slopeCount D g z:=by
    rw [slopeCount,slopeCount,←card_product]
    congr 1;ext u
    simp only [E,P,F,mem_product,mem_filter];grind
  let perm:((G×G)×(G×G))≃((G×G)×(G×G)):=
    {toFun:=fun u=>((u.2.2,u.1.2),(u.1.1,u.2.1))
     invFun:=fun w=>((w.2.1,w.1.2),(w.2.2,w.1.1))
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  have second (t:G):(E.filter (fun u=>M u=t)).card=slopeDiff D f g t*diffReps D (t+v):=by
    rw [slopeDiff,diffReps,←card_product]
    apply card_equiv perm
    rintro ⟨⟨a,b⟩,c,d⟩
    simp only [E,P,M,perm,mem_product,mem_filter,Equiv.coe_fn_mk]
    have iff:g d-f b=t → (a+f b=c+g d+v ↔ a-c=t+v):=by
      rintro rfl;rw [sub_eq_iff_eq_add];constructor <;> intro eq <;> abel_nf at * <;> grind
    grind
  calc
    _=∑ z,(E.filter (fun u=>F u=z)).card:=sum_congr rfl (fun z _=>(first z).symm)
    _=E.card:=fibers E F
    _=∑ t,(E.filter (fun u=>M u=t)).card:=(fibers E M).symm
    _=_:=sum_congr rfl (fun t _=>second t)

theorem slope_mass (D:Finset G) (f g:G→G) :
    (∑ t,slopeDiff D f g t)=D.card^2:=by simp only [slopeDiff,fibers,card_product,pow_two]

#print axioms slope_cross
#print axioms slope_mass
end Green33CrossDilation
