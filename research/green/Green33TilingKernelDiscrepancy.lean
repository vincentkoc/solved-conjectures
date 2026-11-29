import Green33SquareLayerReflection
import Green33TilingPairCaps

/-! Each difference set in a reflected equality tiling contains half
of each quotient kernel, up to an absolute error of one tile size. -/
namespace Green33TotientObstruction
open Finset Green33TilingObstruction
open scoped Classical Pointwise
variable {G K:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K]

omit [Fintype G] in
private theorem cross_disjoint (A B:Finset G) (tile:direct A B) :
    (A-A)∩(B-B)⊆{0} := by
  intro z hz
  obtain ⟨ha,hb⟩:=mem_inter.mp hz
  obtain ⟨a,aa,b,ab,ra⟩:=mem_sub.mp ha
  obtain ⟨c,bc,d,bd,rb⟩:=mem_sub.mp hb
  have eq:((⟨a,aa⟩,⟨d,bd⟩):A×B)=(⟨b,ab⟩,⟨c,bc⟩):=by
    apply tile.injective
    change a+d=b+c
    calc a+d=(a-b)+(b+d):=by abel
         _=(c-d)+(b+d):=by rw [ra,rb]
         _=b+c:=by abel
  have h:a=b:=congrArg (fun v:A×B=>(v.1:G)) eq
  exact mem_singleton.mpr (ra.symm.trans (sub_eq_zero.mpr h))

omit [Fintype G] in
theorem one_diff_cap (Y:Finset G) (d:G) (stable:reflected Y d) :
    2*(Y-Y).card≤Y.card^2+2 := by
  let T:=(Y-Y).erase 0
  have bound:=difference_charge Y T d stable (fun _ h=>mem_sub.mp (mem_erase.mp h).2)
  have sub:targetPairs Y T⊆Y.offDiag:=by
    intro v h
    obtain ⟨pair,good⟩:=mem_targetPairs.mp h
    obtain ⟨a,b⟩:=mem_product.mp pair
    exact mem_offDiag.mpr ⟨a,b,sub_ne_zero.mp (mem_erase.mp good).1⟩
  have cap:=card_le_card sub
  rw [offDiag_card] at cap
  have near: (Y-Y).card≤T.card+1:=by
    by_cases h:0∈Y-Y
    · exact (card_erase_add_one h).ge
    simp [T,erase_eq_of_notMem h]
  have le:=Nat.le_mul_self Y.card
  rw [pow_two];omega

theorem global_balance (m:ℕ) (A B:Finset G) (ac:A.card=m) (bc:B.card=m)
    (s t:G) (ra:reflected A s) (rb:reflected B t) (group:Fintype.card G=m^2) (cover:(A-A)∪(B-B)=univ) :
    m^2≤2*(A-A).card ∧ 2*(A-A).card≤ m^2+2 := by
  have caps:=one_diff_cap B t rb
  rw [bc] at caps
  have non:0< m:=by
    have positive:=Fintype.card_pos (α:=G);rw [group] at positive
    by_contra! z;have zero:m=0:=Nat.eq_zero_of_le_zero z;simp [zero] at positive
  obtain ⟨a,ha⟩:=card_pos.mp (ac ▸ non : 0<A.card)
  obtain ⟨b,hb⟩:=card_pos.mp (bc ▸ non : 0<B.card)
  have zero:0∈(A-A)∩(B-B):=mem_inter.mpr ⟨mem_sub.mpr ⟨a,ha,a,ha,sub_self a⟩,mem_sub.mpr ⟨b,hb,b,hb,sub_self b⟩⟩
  have ic:=card_pos.mpr ⟨_,zero⟩
  have both:=card_union_add_card_inter (A-A) (B-B)
  rw [cover,card_univ,group] at both
  exact ⟨by omega,ac ▸ one_diff_cap A s ra⟩

private theorem lower_kernel (m:ℕ) (A B:Finset G) (ac:A.card=m) (bc:B.card=m)
    (s t:G) (ra:reflected A s) (rb:reflected B t) (group:Fintype.card G=m^2)
    (cover:(A-A)∪(B-B)=univ) (π:G→+K) (onto:Function.Surjective π) :
    fiberMass π 0≤2*((A-A).filter (fun x=>π x=0)).card+m := by
  let E:=A-A
  let T:=E.filter (fun x=>π x≠0)
  have total:m^2≤2*E.card:=(global_balance m A B ac bc s t ra rb group cover).1
  have lower:=difference_charge A T s ra (fun _ h=>mem_sub.mp (mem_filter.mp h).1)
  have upper:=quotient_pair_cap A T π (fun _ h=>(mem_filter.mp h).2)
  rw [ac] at lower upper
  have order:=quotient_card π onto 0
  rw [group] at order
  have kpos:0<Fintype.card K:=Fintype.card_pos
  have cut:2*T.card+fiberMass π 0≤ m^2+m:=by
    apply Nat.le_of_mul_le_mul_left (c:=Fintype.card K) _ kpos
    have up:=Nat.mul_le_mul_left (Fintype.card K) lower
    nlinarith only [up,upper,order]
  have part:=card_filter_add_card_filter_not (s:=E) (p:=fun x=>π x=0)
  change (E.filter (fun x=>π x=0)).card+T.card=E.card at part
  change fiberMass π 0≤2*(E.filter (fun x=>π x=0)).card+m
  omega

theorem kernel_discrepancy (m:ℕ) (A B:Finset G) (ac:A.card=m) (bc:B.card=m)
    (s t:G) (ra:reflected A s) (rb:reflected B t) (group:Fintype.card G=m^2)
    (tile:direct A B) (cover:(A-A)∪(B-B)=univ) (π:G→+K) (onto:Function.Surjective π) :
    |2*(((A-A).filter (fun x=>π x=0)).card:ℤ)-(fiberMass π 0:ℤ)|≤(m:ℤ)+2 := by
  have l:=lower_kernel m A B ac bc s t ra rb group cover π onto
  have r:=lower_kernel m B A bc ac t s rb ra group ((union_comm (B-B) (A-A)).trans cover) π onto
  let E:=(A-A).filter (fun x=>π x=0)
  let F:=(B-B).filter (fun x=>π x=0)
  have int:E∩F⊆{0}:=by
    intro z hz
    obtain ⟨e,f⟩:=mem_inter.mp hz
    exact cross_disjoint A B tile (mem_inter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp f).1⟩)
  have ic: (E∩F).card≤1:= (card_le_card int).trans_eq (card_singleton 0)
  have held:E∪F⊆univ.filter (fun x=>π x=0):=by
    intro z hz
    rcases mem_union.mp hz with h|h <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have uc: (E∪F).card≤fiberMass π 0:=by
    rw [←card_fiberMass,Fintype.card_subtype];exact card_le_card held
  have part:=card_union_add_card_inter E F
  change fiberMass π 0≤2*E.card+m at l
  change fiberMass π 0≤2*F.card+m at r
  change |2*(E.card:ℤ)-(fiberMass π 0:ℤ)|≤(m:ℤ)+2
  rw [abs_le]
  omega

#print axioms kernel_discrepancy
end Green33TotientObstruction
