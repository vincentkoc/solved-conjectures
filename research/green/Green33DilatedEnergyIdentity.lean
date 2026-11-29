import Green33DilatedFrobenius

/-! Energy of the labeled expression x+2y, with all preimages of
the doubling map counted even in even-order groups. -/
namespace Green33DilatedProfile
open Finset Green33ReflectionRigidity Green33TailEnergy
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

private def form (u:G×G):G:=u.1+(u.2+u.2)

set_option backward.isDefEq.respectTransparency false in
omit [Fintype G] in
private theorem card_form (D:Finset G) (z:G) :
    ((D×ˢD).filter (fun u=>form u=z)).card=dilated D z:=by
  classical
  simp only [dilated,diagonalReps,form,card_eq_sum_ones]
  rw [sum_filter,sum_product]
  apply sum_congr rfl;intro x _
  rw [sum_filter]
  apply sum_congr rfl;intro y _
  congr 1
  rw [eq_sub_iff_add_eq,add_comm]

omit [Fintype G] in
theorem dilated_input_card (D:Finset G) (z:G) :
    dilated D z=(D.filter (fun y=>z-(y+y)∈D)).card := by
  rw [←card_form]
  apply card_bij (fun p _ => p.2)
  · rintro ⟨a,b⟩ hp
    obtain ⟨hp,h⟩:=mem_filter.mp hp
    obtain ⟨ha,hb⟩:=mem_product.mp hp
    change a+(b+b)=z at h
    exact mem_filter.mpr ⟨hb,by rwa [←h,add_sub_cancel_right]⟩
  · rintro ⟨a,b⟩ hp ⟨u,v⟩ hv eq
    change b=v at eq
    subst v
    have h:= (mem_filter.mp hp).2
    have j:= (mem_filter.mp hv).2
    change a+(b+b)=z at h
    change u+(b+b)=z at j
    exact Prod.ext (add_right_cancel (h.trans j.symm)) rfl
  · intro b hb
    obtain ⟨hb,h⟩:=mem_filter.mp hb
    exact ⟨(z-(b+b),b),mem_filter.mpr ⟨mem_product.mpr ⟨h,hb⟩,by dsimp [form];abel⟩,rfl⟩

omit [Fintype G] in
theorem dilated_le_card (D:Finset G) (z:G) : dilated D z≤D.card:=by
  rw [←card_form]
  apply card_le_card_of_injOn (f:=Prod.snd)
  · intro p hp;exact (mem_product.mp (mem_filter.mp hp).1).2
  · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv eq
    change b=v at eq
    subst v
    have h:= (mem_filter.mp hab).2
    have j:= (mem_filter.mp huv).2
    change a+(b+b)=z at h
    change u+(b+b)=z at j
    exact Prod.ext (add_right_cancel (h.trans j.symm)) rfl

omit [AddCommGroup G] in
private theorem fibers {I:Type} (E:Finset I) (f:I→G) :
    (∑ z:G,(E.filter (fun u=>f u=z)).card)=E.card:=by
  simpa using sum_card_fiberwise_eq_card_filter E (univ:Finset G) f

theorem dilated_mass (D:Finset G) : ∑ z:G,dilated D z=D.card^2:=by
  simp only [←card_form,fibers,card_product,pow_two]

/-- Count the labeled collisions at an arbitrary output displacement. -/
theorem dilated_correlation (D:Finset G) (t:G) :
    (∑ z:G,dilated D (z+t)*dilated D z)=∑ h:G,diffReps D h*diffReps D (h+h+t):=by
  let P:=D×ˢD
  let E:=(P×ˢP).filter (fun u=>form u.1=form u.2+t)
  let f (u:(G×G)×(G×G)):=form u.2
  let g (u:(G×G)×(G×G)):=u.2.2-u.1.2
  have first (z:G):(E.filter (fun u=>f u=z)).card=dilated D (z+t)*dilated D z:=by
    rw [←card_form,←card_form,←card_product]
    congr 1;ext u
    simp only [E,P,f,mem_product,mem_filter]
    grind
  let perm:((G×G)×(G×G))≃((G×G)×(G×G)):=
    {toFun:=fun u=>((u.2.2,u.1.2),(u.1.1,u.2.1))
     invFun:=fun v=>((v.2.1,v.1.2),(v.2.2,v.1.1))
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  have second (h:G):(E.filter (fun u=>g u=h)).card=diffReps D h*diffReps D (h+h+t):=by
    rw [diffReps,diffReps,←card_product]
    apply card_equiv perm
    rintro ⟨⟨x,y⟩,⟨w,v⟩⟩
    simp only [E,P,g,form,perm,mem_product,mem_filter,Equiv.coe_fn_mk]
    have eq:v-y=h → (x+(y+y)=w+(v+v)+t ↔ x-w=h+h+t):=by
      rintro rfl
      rw [sub_eq_iff_eq_add]
      constructor <;> intro e <;> abel_nf at * <;> grind
    grind
  calc
    _=∑ z:G,(E.filter (fun u=>f u=z)).card:=sum_congr rfl (fun z _=>(first z).symm)
    _=E.card:=fibers _ _
    _=∑ h:G,(E.filter (fun u=>g u=h)).card:=(fibers _ _).symm
    _=_:=sum_congr rfl (fun h _=>second h)

theorem dilated_energy (D:Finset G) :
    (∑ z:G,(dilated D z)^2)=∑ h:G,diffReps D h*diffReps D (h+h):=by
  simpa only [add_zero,pow_two] using dilated_correlation D 0

#print axioms dilated_correlation
#print axioms dilated_le_card
#print axioms dilated_input_card
#print axioms dilated_mass
#print axioms dilated_energy
end Green33DilatedProfile
