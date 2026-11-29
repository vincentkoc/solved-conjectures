import Green53CommonColourDoubles

/-! # A small set of omitted tuples leaves every marginal surjective -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green53ColourProducts

variable {ι V : Type*}

noncomputable def evaluation_fibre [DecidableEq ι] (i : ι) (v : V) :
    {y : ι → V // y i=v} ≃ ({j : ι // j ≠ i} → V) :=
  let e := Equiv.funSplitAt i V
  (e.subtypeEquiv (p := fun y => y i=v) (q := fun p => p.1=v) (fun _ => Iff.rfl)).trans
    { toFun := fun p => p.1.2
      invFun := fun g => ⟨(v,g),rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.property.symm rfl)
      right_inv := fun _ => rfl }

theorem evaluation_balance [Fintype ι] [Fintype V] (i : ι) (v : V) :
    Nat.card {y : ι → V // y i=v} * Fintype.card V = Fintype.card (ι → V) := by
  classical
  rw [Nat.card_congr (evaluation_fibre i v),Nat.card_eq_fintype_card,mul_comm]
  exact (Fintype.card_congr (Equiv.funSplitAt i V) |>.trans (Fintype.card_prod ..)).symm

theorem dense_marginals [Fintype ι] [Fintype V] (Y : Finset (ι → V))
    (few : (Nat.card (ι → V) - Y.card) * Nat.card V < Nat.card (ι → V)) :
    ∀ i v, ∃ y∈Y, y i=v := by
  classical
  intro i v
  by_contra! none
  have incl : univ.filter (fun y : ι → V => y i=v) ⊆ univ \ Y := by
    intro y hy
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => none y h (mem_filter.mp hy).2⟩
  have count := card_le_card incl
  have h := evaluation_balance i v
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at count
  simp only [Nat.card_eq_fintype_card] at few
  exact (Nat.not_lt_of_ge (le_trans (le_of_eq h.symm) (Nat.mul_le_mul_right (Fintype.card V) count))) few

theorem diagonal_marginals (i : ι) (v : V) :
    ∃ y ∈ Set.range (fun x : V => fun _ : ι => x), y i=v :=
  ⟨fun _ => v,⟨v,rfl⟩,rfl⟩

end Green53ColourProducts

#print axioms Green53ColourProducts.evaluation_fibre
#print axioms Green53ColourProducts.evaluation_balance
#print axioms Green53ColourProducts.dense_marginals
#print axioms Green53ColourProducts.diagonal_marginals
