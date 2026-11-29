import Green33DefectOneTileMass
import Green33SquareOrderFoldedMasks

/-! Mixed sums of an odd budget at order 2m(m+1) tile the odd
coset uniquely. Its two layers have sizes m and m+1 in either order. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
theorem labels_coeff (D:Finset G) (z:G):(labels D).coeff z=if z∈D then 1 else 0:=by
  simp [labels,pt,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

omit [Fintype G] in
theorem labels_pos (D:Finset G) (z:G):0≤(labels D).coeff z:=by rw [labels_coeff];split_ifs <;> decide

private theorem hits (A B:Finset G) (z:G) (hz:z∈A+B):1≤(labels A*labels B).coeff z:=by
  obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp hz
  rw [coeff_conv]
  have h:=single_le_sum (s:=univ) (f:=fun t:G=>(labels A).coeff t*(labels B).coeff (-t+z))
    (fun i _=>mul_nonneg (labels_pos _ _) (labels_pos _ _)) (mem_univ a)
  rw [←eq,neg_add_cancel_left,labels_coeff,labels_coeff,if_pos ha,if_pos hb,one_mul] at h
  simpa only [eq] using h

theorem parity_layers (D:Finset G) (m:ℕ) (k:D.card=2*m+1) (order:Fintype.card G=2*(m*(m+1)))
    (full:D+D=univ) (π:G→+ZMod 2) (onto:Function.Surjective π):
    let A:=D.filter (fun z=>π z=0)
    let B:=D.filter (fun z=>π z≠0)
    ((A.card=m ∧ B.card=m+1) ∨ (B.card=m ∧ A.card=m+1)) ∧
      labels A*labels B=labels (groupFiber π 1) ∧ labels A+labels B=labels D:=by
  let A:=D.filter (fun z=>π z=0)
  let B:=D.filter (fun z=>π z≠0)
  change ((_ ∧ _) ∨ (_ ∧ _)) ∧ labels A*labels B=_ ∧ labels A+labels B=_
  have two (z:ZMod 2):z=0 ∨ z=1:=by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  have cos:groupFiber π 1⊆A+B:=by
    intro z hz
    obtain ⟨a,ha,b,hb,h⟩:=mem_add.mp (show z∈D+D from full ▸ mem_univ _)
    have bit:π a+π b=1:=by rw [←map_add,h];exact (mem_filter.mp hz).2
    rcases two (π a) with az|ao
    · have bo:π b=1:=by simpa only [az,zero_add] using bit
      exact mem_add.mpr ⟨a,mem_filter.mpr ⟨ha,az⟩,b,mem_filter.mpr ⟨hb,bo ▸ (by decide : (1:ZMod 2)≠0)⟩,h⟩
    have bz:π b=0:=by rw [ao] at bit;exact add_left_cancel (bit.trans (add_zero _).symm)
    exact mem_add.mpr ⟨b,mem_filter.mpr ⟨hb,bz⟩,a,mem_filter.mpr ⟨ha,ao ▸ (by decide : (1:ZMod 2)≠0)⟩,by rw [add_comm,h]⟩
  have total:A.card+B.card=2*m+1:=(card_filter_add_card_filter_not ..).trans k
  have t:=equal_fibers π onto 1
  rw [ZMod.card,order] at t
  have sz:(groupFiber π 1).card=m*(m+1):=by omega
  have p:m*(m+1)≤A.card*B.card:=sz ▸ (card_le_card cos).trans card_add_le
  have near:(A.card:ℤ)-(B.card:ℤ)≤1 ∧ (B.card:ℤ)-(A.card:ℤ)≤1:=by
    have a: (A.card:ℤ)+B.card=2*m+1:=by exact_mod_cast total
    have b: (m:ℤ)*(m+1)≤A.card*B.card:=by exact_mod_cast p
    have sq:((A.card:ℤ)-B.card)^2≤1:=by nlinarith only [congrArg (fun x:ℤ=>x^2) a,b]
    constructor <;> by_contra! hh <;> nlinarith only [sq,hh]
  have cases:(A.card=m ∧ B.card=m+1) ∨ (B.card=m ∧ A.card=m+1):=by omega
  refine ⟨cases,?_,?_⟩
  · let X:=labels A*labels B
    let Y:=labels (groupFiber π 1)
    have le (z:G):Y.coeff z≤X.coeff z:=by
      dsimp only [Y,X];rw [labels_coeff]
      split_ifs with h
      · exact hits A B z (cos h)
      exact positive_product _ _ (labels_pos A) (labels_pos B) z
    have sm:Green33FiniteDefectOne.total X=Green33FiniteDefectOne.total Y:=by
      dsimp only [X,Y]
      rw [total_mul]
      change (∑ _,_)*(∑ _,_)=(∑ _,_)
      rw [label_total,label_total,label_total,sz]
      rcases cases with e|e <;> rw [e.1,e.2] <;> push_cast <;> ring
    ext z
    have lim:=sum_le_sum (s:=univ.erase z) (fun w _=>le w)
    have a:=sum_erase_add univ (fun w:G=>X.coeff w) (mem_univ z)
    have b:=sum_erase_add univ (fun w:G=>Y.coeff w) (mem_univ z)
    change (∑ w:G,X.coeff w)=∑ w:G,Y.coeff w at sm
    exact le_antisymm (by change X.coeff z≤Y.coeff z;omega) (le z)
  ext z
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,labels_coeff,A,B,mem_filter]
  split_ifs <;> simp_all

#print axioms parity_layers
end
end Green33FiniteDefectOne
