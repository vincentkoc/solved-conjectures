import Green53SurjectiveColourMarginals

/-! # A pair of disjoint evaluation fibres has twice the mass of one fibre -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green53ColourProducts

variable {ι V : Type*} [Fintype ι] [Fintype V]

noncomputable def pair_filter (i : ι) (a b : V) : Finset (ι → V) :=
  univ.filter (fun x => x i=a ∨ x i=b)

theorem two_value_count (i : ι) (a b : V) (ne : a≠b) :
    (pair_filter i a b).card * Nat.card V = 2*Nat.card (ι → V) := by
  classical
  let fib (c : V) := univ.filter (fun x : ι → V => x i=c)
  have dis : Disjoint (fib a) (fib b) := by
    apply disjoint_left.mpr
    intro x ha hb
    exact ne (((mem_filter.mp ha).2).symm.trans (mem_filter.mp hb).2)
  have eq' : pair_filter i a b=fib a ∪ fib b := by
    ext x;simp [pair_filter,fib]
  have size (c : V) : (fib c).card * Nat.card V = Nat.card (ι → V) := by
    have h := evaluation_balance i c
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,fib] using h
  rw [eq',card_union_of_disjoint dis,add_mul,size,size,two_mul]

end Green53ColourProducts

#print axioms Green53ColourProducts.pair_filter
#print axioms Green53ColourProducts.two_value_count
