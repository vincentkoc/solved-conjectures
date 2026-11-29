import Mathlib

/-! Count represented differences of a centrally symmetric finite set.
Reflection and transposition double every witnessed difference except
for the pairs fixed by their composition. -/
namespace Green33TotientObstruction
open Finset
open scoped Classical Pointwise

def reflected {G:Type*} [AddCommGroup G] (A:Finset G) (d:G):Prop:=∀ x∈A,d-x∈A

noncomputable def targetPairs {G:Type*} [AddCommGroup G] (A T:Finset G):Finset (G×G):=
  (A×ˢA).filter (fun v=>v.1-v.2∈T)

theorem mem_targetPairs {G:Type*} [AddCommGroup G] {A T:Finset G} {v:G×G} :
    v∈targetPairs A T ↔ v∈A×ˢA ∧ v.1-v.2∈T := mem_filter

theorem difference_charge {G:Type*} [AddCommGroup G] (A T:Finset G) (d:G) (symm:reflected A d)
    (cover:∀ u∈T,∃ a∈A,∃ b∈A,a-b=u) : 2*T.card≤(targetPairs A T).card+A.card := by
  let f (v:G×G):G:=v.1-v.2
  let g (a:G):G:=a-(d-a)
  have each (u:G) (hu:u∈T) :
      2≤((A×ˢA).filter (fun v=>f v=u)).card+(A.filter (fun a=>g a=u)).card:=by
    obtain ⟨a,ha,b,hb,eq⟩:=cover u hu
    let P:=(A×ˢA).filter (fun v=>f v=u)
    have p:(a,b)∈P:=mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,eq⟩
    by_cases same:a=d-b
    · have comp:d-a=b:=by rw [same];abel
      have hit:a∈A.filter (fun a=>g a=u):=mem_filter.mpr ⟨ha,by dsimp only [g];rwa [comp]⟩
      have first:=card_pos.mpr ⟨_,p⟩
      have second:=card_pos.mpr ⟨_,hit⟩
      change 2≤P.card+_;omega
    have q:(d-b,d-a)∈P:=mem_filter.mpr ⟨mem_product.mpr ⟨symm b hb,symm a ha⟩,by
      change (d-b)-(d-a)=u;rw [←eq];abel⟩
    have more:1<P.card:=one_lt_card.mpr ⟨_,p,_,q,fun e=>same (congrArg Prod.fst e)⟩
    change 2≤P.card+_;omega
  have all:=sum_le_sum each
  have pairs:(∑ u∈T,((A×ˢA).filter (fun v=>f v=u)).card)=(targetPairs A T).card:=
    sum_card_fiberwise_eq_card_filter (A×ˢA) T f
  have diag:(∑ u∈T,(A.filter (fun a=>g a=u)).card)=(A.filter (fun a=>g a∈T)).card:=
    sum_card_fiberwise_eq_card_filter A T g
  rw [sum_add_distrib,pairs,diag,sum_const,nsmul_eq_mul,Nat.cast_id] at all
  have cap:=card_filter_le A (fun a=>g a∈T)
  omega

/-- Differences avoiding zero in a quotient lose at least the
equal-residue pairs. Counts are integral throughout. -/
theorem quotient_pair_cap {G K:Type*} [AddCommGroup G] [AddCommGroup K] [Fintype K]
    (A T:Finset G) (π:G→+K) (apart:∀ t∈T,π t≠0) :
    Fintype.card K*(targetPairs A T).card+A.card^2≤Fintype.card K*A.card^2 := by
  let S (r:K):=A.filter (fun a=>π a=r)
  let F:=(A×ˢA).filter (fun v=>π v.1=π v.2)
  have partition:(∑ r:K,(S r).card)=A.card:=by
    simpa [S] using sum_card_fiberwise_eq_card_filter A (univ:Finset K) π
  have same:(∑ r:K,(S r).card^2)=F.card:=by
    have fib (r:K):F.filter (fun v=>π v.1=r)=S r×ˢS r:=by
      ext v
      simp only [F,S,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨⟨a,b⟩,e⟩,v⟩;exact ⟨⟨a,v⟩,b,e ▸ v⟩
      rintro ⟨⟨a,x⟩,b,y⟩;exact ⟨⟨⟨a,b⟩,x.trans y.symm⟩,x⟩
    calc
      _ = ∑ r:K,(F.filter (fun v=>π v.1=r)).card := by
        apply sum_congr rfl;intro r _;rw [fib,card_product,pow_two]
      _ = _ := by simpa using sum_card_fiberwise_eq_card_filter F (univ:Finset K) (fun v=>π v.1)
  have cauchy:=sq_sum_le_card_mul_sum_sq (s:=(univ:Finset K)) (f:=fun r=>(S r).card)
  rw [partition,card_univ,same,Nat.cast_id] at cauchy
  have dis:Disjoint (targetPairs A T) F:=by
    rw [disjoint_left]
    intro v hv hf
    apply apart _ (mem_filter.mp hv).2
    rw [map_sub,(mem_filter.mp hf).2,sub_self]
  have sub:targetPairs A T∪F⊆A×ˢA:=union_subset (filter_subset ..) (filter_subset ..)
  have count:=card_le_card sub
  rw [card_union_of_disjoint dis,card_product,←pow_two] at count
  have mult:=Nat.mul_le_mul_left (Fintype.card K) count
  rw [Nat.mul_add] at mult
  omega

#print axioms difference_charge
#print axioms quotient_pair_cap
end Green33TotientObstruction
