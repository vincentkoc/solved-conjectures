import Green33TailEnergy

/-! Polarization of the ordered sum and difference energy identities. -/
namespace Green33BipartiteEnergy
open Finset Green33Multiplicity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def mixed (I J : Finset G) (t : G) :=
  ((I ×ˢ J).filter fun p => p.1+p.2=t).card

omit [AddCommGroup G] in
private theorem fibers {α : Type*} (B : Finset α) (f : α→G) :
    (∑ t,(B.filter fun a=>f a=t).card)=B.card := by
  simpa using sum_card_fiberwise_eq_card_filter B univ f

theorem mixed_mass (I J : Finset G) : ∑ t,mixed I J t=I.card*J.card := by
  simp only [mixed,fibers,card_product]

omit [Fintype G] in
private theorem mixed_sum (I J : Finset G) (t : G) :
    mixed I J t=∑ i∈I,∑ j∈J,if i+j=t then 1 else 0 := by
  simp only [mixed,card_filter,sum_product]

omit [Fintype G] in
theorem mixed_comm (I J : Finset G) (t : G) : mixed I J t=mixed J I t := by
  rw [mixed_sum,mixed_sum,sum_comm]
  simp only [add_comm]

omit [Fintype G] in
theorem split (I J : Finset G) (dis : Disjoint I J) (t : G) :
    reps (I∪J) t=reps I t+reps J t+2*mixed I J t := by
  have left (B : Finset G) : mixed (I∪J) B t=mixed I B t+mixed J B t := by
    simp only [mixed_sum,sum_union dis]
  have right (B : Finset G) : mixed B (I∪J) t=mixed B I t+mixed B J t := by
    rw [mixed_comm B (I∪J),left,mixed_comm I B,mixed_comm J B]
  change mixed (I∪J) (I∪J) t=mixed I I t+mixed J J t+2*mixed I J t
  rw [left,right,right,mixed_comm J I]
  omega

/-- The mixed sum energy is the inner product of the two internal difference
profiles, including the ordinary zero difference in both profiles. -/
theorem mixed_energy (I J : Finset G) :
    ∑ t,diffReps I t*diffReps J t=∑ t,(mixed I J t)^2 := by
  let f (p : G×G) := p.1-p.2
  let Q := ((I ×ˢ I) ×ˢ (J ×ˢ J)).filter fun p => f p.1=f p.2
  calc (∑ t,diffReps I t*diffReps J t)=∑ t,(Q.filter fun p => f p.1=t).card := by
         apply sum_congr rfl;intro t _
         rw [diffReps,diffReps,←card_product]
         congr 1;ext p
         simp only [Q,f,mem_product,mem_filter]
         grind
       _ = Q.card := fibers Q _
       _ = I.addEnergy J := by
         apply card_equiv ((Equiv.refl (G×G)).prodCongr (Equiv.prodComm G G))
         rintro ⟨⟨a,b⟩,c,d⟩
         simp only [Q,f,mem_filter,mem_product,sub_eq_sub_iff_add_eq_add]
         change _ ↔ (((a∈I ∧ b∈I) ∧ d∈J ∧ c∈J) ∧ a+d=b+c)
         rw [add_comm c b]
         tauto
       _ = _ := addEnergy_eq_sum_sq I J

#print axioms mixed_mass
#print axioms mixed_comm
#print axioms split
#print axioms mixed_energy
end Green33BipartiteEnergy
