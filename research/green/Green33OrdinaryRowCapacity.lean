import Green33CyclicRowCriterion

/-! The ordered pair program is a finite relaxation of an ordinary
basis after charging the labels that represent a sum by equal summands. -/
namespace Green33ForcedCycles
open Finset Green33CycleProfiles Green33ForcedLift
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
private theorem point_capacity (A : Finset G) (g : G) (hit : g∈A+A) :
    2 ≤ ((A×ˢA).filter fun p => p.1+p.2=g).card + (A.filter fun x=>x+x=g).card := by
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
  let T := (A×ˢA).filter fun p=>p.1+p.2=g
  have ab : (a,b)∈T := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,eq⟩
  by_cases ne:a=b
  · subst b
    have d : a ∈ A.filter fun x=>x+x=g := mem_filter.mpr ⟨ha,eq⟩
    have first := card_pos.mpr (show T.Nonempty from ⟨_,ab⟩)
    have second := card_pos.mpr (show (A.filter fun x=>x+x=g).Nonempty from ⟨_,d⟩)
    change 2 ≤ T.card+_
    omega
  have ba : (b,a)∈T := mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,(add_comm _ _).trans eq⟩
  have sub : {(a,b),(b,a)} ⊆ T := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ab ba
  have bound := card_le_card sub
  rw [card_pair (fun h => ne (congrArg Prod.fst h))] at bound
  change 2 ≤ T.card+_
  omega

theorem group_row_capacity {M : ℕ+} (π : G →+ ZMod M) (A : Finset G)
    (full : A+A=univ) (z : ZMod M) :
    2*(part π univ z).card ≤ ((A×ˢA).filter fun p=>π (p.1+p.2)=z).card +
      (A.filter fun x=>π (x+x)=z).card := by
  classical
  let T := part π univ z
  have total := sum_le_sum (s:=T) (fun g _=>point_capacity A g (full ▸ mem_univ g))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,
    sum_card_fiberwise_eq_card_filter (A×ˢA) T (fun p=>p.1+p.2),
    sum_card_fiberwise_eq_card_filter A T (fun x=>x+x)] at total
  simpa only [T,part,mem_filter,mem_univ,true_and,Nat.cast_id,mul_comm 2] using total

#print axioms group_row_capacity
end Green33ForcedCycles
