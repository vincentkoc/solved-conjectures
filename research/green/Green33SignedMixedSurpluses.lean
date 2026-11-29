import Green33BipartiteMixedEnergy

/-! The signed deviations from one for mixed sums and differences have
equal squared norms and obey a pointwise reassociation identity. -/
namespace Green33SparseReflection
open Finset Green33BipartiteEnergy Green33TailEnergy
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def surplus (A C:Finset G) (x:G):ℤ:=(mixed A C x:ℤ)-1

omit [Fintype G] in
private theorem neg_difference (C:Finset G) (t:G):diffReps (-C) t=diffReps C t := by
  apply card_equiv ((Equiv.prodComm G G).trans ((Equiv.neg G).prodCongr (Equiv.neg G)))
  rintro ⟨a,b⟩
  change ((a,b)∈((-C)×ˢ(-C)).filter (fun p:G×G=>p.1-p.2=t)) ↔
    (-b,-a)∈(C×ˢC).filter (fun p:G×G=>p.1-p.2=t)
  have negmem (x:G):x∈-C ↔ -x∈C:=by
    constructor
    · intro h;obtain ⟨y,hy,rfl⟩:=mem_neg.mp h;simpa only [neg_neg] using hy
    intro h;exact mem_neg.mpr ⟨-x,h,neg_neg x⟩
  simp only [mem_filter,mem_product,negmem,show -b- -a=a-b by abel]
  tauto

theorem surplus_energy (A C:Finset G) :
    ∑ z,surplus A (-C) z^2=∑ z,surplus A C z^2 := by
  have e:=mixed_energy A (-C)
  simp only [neg_difference,mixed_energy] at e
  have energy:(∑ z:G,(mixed A (-C) z:ℤ)^2)=∑ z:G,(mixed A C z:ℤ)^2:=by exact_mod_cast e.symm
  have mass:(∑ z:G,(mixed A (-C) z:ℤ))=∑ z:G,(mixed A C z:ℤ):=by
    exact_mod_cast (show (∑ z:G,mixed A (-C) z)=∑ z:G,mixed A C z by simp only [mixed_mass,card_neg])
  simp only [surplus,sub_sq,one_pow,mul_one,sum_add_distrib,sum_sub_distrib,←mul_sum,energy,mass]

omit [Fintype G] in
private theorem mixed_indicators (A C:Finset G) (t:G):
    mixed A C t=∑ c∈C,if t-c∈A then 1 else 0 := by
  simp only [mixed,card_filter,sum_product]
  rw [sum_comm]
  apply sum_congr rfl;intro c _
  simp only [←eq_sub_iff_add_eq,Finset.sum_ite_eq']

omit [Fintype G] in
theorem surplus_associates (A C:Finset G) (w:G):
    ∑ x∈C,surplus A C (w+x)=∑ x∈C,surplus A (-C) (w-x) := by
  simp only [surplus,sum_sub_distrib,←Nat.cast_sum]
  congr 2
  simp only [mixed_indicators]
  rw [sum_comm]
  apply sum_congr rfl;intro a _
  change (∑ b∈C,if w+b-a∈A then 1 else 0)=∑ b∈-C,if w-a-b∈A then 1 else 0
  have negset:-C=C.image (fun b:G=>-b):=by ext b;simp only [mem_neg,mem_image]
  rw [negset,sum_image (fun _ _ _ _ eq=>neg_injective eq)]
  simp only [sub_neg_eq_add,add_sub_right_comm]

theorem surplus_nonnegative (A C:Finset G) (full:A+C=univ) (z:G):0≤surplus A C z:=by
  obtain ⟨a,ha,c,hc,he⟩:=mem_add.mp (show z∈A+C from full ▸ mem_univ _)
  have pos:0<mixed A C z:=card_pos.mpr ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,he⟩⟩
  dsimp only [surplus];omega

theorem surplus_mass (A C:Finset G) (e:ℕ) (size:A.card*C.card=Fintype.card G+e):
    ∑ z,surplus A C z=e := by
  simp only [surplus,sum_sub_distrib,←Nat.cast_sum,mixed_mass,size,Nat.cast_add,sum_const,card_univ,nsmul_eq_mul,mul_one,add_sub_cancel_left]

#print axioms surplus_energy
#print axioms surplus_associates
#print axioms surplus_nonnegative
#print axioms surplus_mass
end Green33SparseReflection
