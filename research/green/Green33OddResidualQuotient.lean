import Green33OddResidualGoodShifts

/-! A dense symmetric target for sums of unpaired labels forces an even quotient. -/
namespace Green33OddResidual
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- A set containing more than half of a reflection-invariant target has two
elements summing to the reflection parameter. -/
private theorem reflected_pair (J Y : Finset G) (s:G) (sub:J⊆Y)
    (stable : ∀ y∈Y,s-y∈Y) (large:Y.card<2*J.card) :
    ∃ x∈J, ∃ y∈J, x+y=s := by
  let R := J.image (s-·)
  have size : R.card=J.card := card_image_of_injective _ sub_right_injective
  have both : J∪R⊆Y := by
    apply union_subset sub
    rintro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact stable y (sub hy)
  have u := card_le_card both
  have e := card_union_add_card_inter J R
  have p : 0<(J∩R).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp p
  obtain ⟨j,h⟩ := mem_inter.mp hx
  obtain ⟨y,hy,eq⟩ := mem_image.mp h
  exact ⟨x,j,y,hy,by rw [←eq];abel⟩

/-- The difference subgroup of the good labels witnesses a nonzero element of
order two in the quotient. This requires just three finite cardinality bounds. -/
theorem quotient_witness (U Y : Finset G) (c:G) (nonempty : U.Nonempty)
    (unpaired : ∀ x∈U,c-x∉U) (stable : ∀ y∈Y,c+c-y∈Y)
    (tight : 16*Y.card≤17*U.card) (few : 256*(∑ b∈U,misses U Y b)≤U.card^2) :
    let B := good U Y
    ∃ H : AddSubgroup G, (H:Set G)=((B-B:Finset G):Set G) ∧
      ∃ b∈B, (b+b-c)+(b+b-c)∈H ∧ b+b-c∉H := by
  let B := good U Y
  let F := B-B
  have sz : 15*U.card≤16*B.card := good_size U Y nonempty few
  have dif : 13*F.card≤16*U.card := good_difference_size U Y nonempty tight
  have up := card_pos.mpr nonempty
  have ne : B.Nonempty := card_pos.mp (by omega)
  have small : 2*F.card<3*B.card := by omega
  let H := differenceGroup B ne small
  have memH (z:G) : z∈H ↔ z∈F := Iff.rfl
  obtain ⟨b,hb⟩ := ne
  let J := shift B b∩Y
  have inside : B⊆U := filter_subset ..
  have m : misses B Y b≤misses U Y b := card_le_card (filter_subset_filter _ inside)
  have fewb : 16*misses U Y b≤U.card := (mem_filter.mp hb).2
  have eq : J.card+misses B Y b=B.card := translate_count B Y b
  have big : Y.card<2*J.card := by omega
  obtain ⟨x,hx,y,hy,r⟩ := reflected_pair J Y (c+c) inter_subset_right stable big
  obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨v,hv,ev⟩ := mem_image.mp (mem_inter.mp hy).1
  have ah : b-a∈H := (memH _).mpr (sub_mem_sub hb ha)
  have vh : b-v∈H := (memH _).mpr (sub_mem_sub hb hv)
  have twice : (b+b-c)+(b+b-c)∈H := by
    convert H.add_mem ah vh using 1
    change b+a=x at ea
    change b+v=y at ev
    abel_nf at *
    linear_combination (norm:=abel) ea+ev+r
  refine ⟨H,rfl,b,hb,twice,?_⟩
  intro half
  let R := B.image (c-·)
  have disj : Disjoint B R := by
    apply disjoint_left.mpr
    intro z bz rz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp rz
    exact unpaired _ (inside hw) (inside bz)
  have incl : B∪R⊆shift F b := by
    apply union_subset
    · intro z hz
      exact mem_shift.mpr (sub_mem_sub hz hb)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      apply mem_shift.mpr
      apply (memH _).mp
      have d : b-w∈H := (memH _).mpr (sub_mem_sub hb hw)
      convert H.add_mem (H.neg_mem half) d using 1
      abel
  have cnt := card_le_card incl
  rw [card_union_of_disjoint disj] at cnt
  have rs : R.card=B.card := card_image_of_injective _ sub_right_injective
  have fs : (shift F b).card=F.card := card_image_of_injective _ (add_right_injective b)
  omega

/-- In odd order, a subgroup contains every element whose double it contains. -/
theorem odd_half (H : AddSubgroup G) (odd : Odd (Fintype.card G)) (x:G) (twice:x+x∈H) : x∈H := by
  obtain ⟨m,hm⟩ := odd
  have eq : x=(m+1)•(x+x) := by
    calc
      x = (Fintype.card G+1)•x := by simp [add_nsmul,card_nsmul_eq_zero]
      _ = (m+1)•(x+x) := by rw [←two_nsmul,smul_smul];congr 1;omega
  exact eq ▸ H.nsmul_mem twice _

/-- In an odd group, more than one in 256 ordered residual pairs misses every
symmetric target of size at most 17/16 of the residual. -/
theorem odd_misses (U Y : Finset G) (c:G) (odd : Odd (Fintype.card G)) (nonempty : U.Nonempty)
    (unpaired : ∀ x∈U,c-x∉U) (stable : ∀ y∈Y,c+c-y∈Y) (tight : 16*Y.card≤17*U.card) :
    U.card^2<256*(∑ b∈U,misses U Y b) := by
  by_contra! few
  obtain ⟨H,_,b,_,twice,no⟩ := quotient_witness U Y c nonempty unpaired stable tight few
  exact no (odd_half H odd _ twice)

#print axioms quotient_witness
#print axioms odd_half
#print axioms odd_misses
end Green33OddResidual
