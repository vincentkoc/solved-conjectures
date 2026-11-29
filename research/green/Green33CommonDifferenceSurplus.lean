import Mathlib

/-! Common differences of two near-tiling factors arise from collisions
inside the individual fibres of the mixed addition map. -/
namespace Green33DifferenceMixing
open Finset
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A mixed surjection with e extra pairs allows at most e(e+1)
distinct common nonzero difference values. -/
theorem common_differences (A C:Finset G) (mixed:A+C=univ) (e:ℕ)
    (excess:A.card*C.card=Fintype.card G+e) :
    ((A-A)∩(C-C)).card≤1+e*(e+1) := by
  let P:=A×ˢC
  let f (p:G×G):G:=p.1+p.2
  let F (z:G):Finset (G×G):=P.filter (fun p=>f p=z)
  let b (z:G):ℕ:=(F z).card-1
  have pos (z:G):0<(F z).card:=by
    obtain ⟨a,ha,c,hc,eq⟩:=mem_add.mp (show z∈A+C from mixed ▸ mem_univ _)
    exact card_pos.mpr ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,eq⟩⟩
  have each (z:G):(F z).card=b z+1:=by dsimp only [b];have h:=pos z;omega
  have total:P.card=∑ z:G,(F z).card:=card_eq_sum_card_fiberwise (f:=f) (fun _ _=>mem_univ _)
  have sum:(∑ z:G,b z)=e:=by
    have count:P.card=A.card*C.card:=card_product ..
    rw [count,excess] at total
    simp only [each,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at total
    change Fintype.card G+e=(∑ z:G,b z)+Fintype.card G at total
    omega
  let dir (p:(G×G)×(G×G)):G:=p.1.1-p.2.1
  let V (z:G):Finset G:=(F z).offDiag.image dir
  have sub:(A-A)∩(C-C)⊆insert 0 (univ.biUnion V):=by
    intro d hd
    by_cases zero:d=0
    · simp [zero]
    apply mem_insert_of_mem
    obtain ⟨a,ha,x,hx,eq⟩:=mem_sub.mp (mem_inter.mp hd).1
    obtain ⟨c,hc,y,hy,eq'⟩:=mem_sub.mp (mem_inter.mp hd).2
    have pair:a+y=x+c:=calc
      _=(a-x)+(x+y):=by abel
      _=(c-y)+(x+y):=by rw [eq,eq']
      _=_:=by abel
    have ne:(a,y)≠(x,c):=by
      intro h
      have he:=congrArg Prod.fst h
      apply zero;rw [←eq];exact sub_eq_zero.mpr he
    apply mem_biUnion.mpr
    refine ⟨a+y,mem_univ _,mem_image.mpr ⟨((a,y),(x,c)),mem_offDiag.mpr ⟨?_,?_,ne⟩,eq⟩⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hy⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hc⟩,pair.symm⟩
  have bound (z:G):(V z).card≤(e+1)*b z:=by
    have bz:b z≤e:=by rw [←sum];exact single_le_sum (fun i _=>Nat.zero_le (b i)) (mem_univ z)
    calc
      _≤(F z).offDiag.card:=card_image_le
      _=(b z+1)*b z:=by rw [offDiag_card,each,Nat.mul_succ];omega
      _≤_:=Nat.mul_le_mul_right _ (by omega)
  calc
    _≤_:=card_le_card sub
    _≤(univ.biUnion V).card+1:=card_insert_le ..
    _≤(∑ z:G,(V z).card)+1:=Nat.add_le_add_right card_biUnion_le _
    _≤(∑ z:G,(e+1)*b z)+1:=Nat.add_le_add_right (sum_le_sum (fun z _=>bound z)) _
    _=_:=by rw [←mul_sum,sum];ring

#print axioms common_differences
end Green33DifferenceMixing
