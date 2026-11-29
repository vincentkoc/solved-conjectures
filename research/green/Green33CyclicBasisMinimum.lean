import Green33CyclicDiagonalQuotients

/-! Literal minimum cardinalities for ordinary cyclic bases and for bases
whose quotient labels lie in a fixed support. -/
namespace Green33DiagonalLift
open Finset
open scoped Pointwise

noncomputable def leastCard {α : Type*} (P : Finset α → Prop) : ℕ :=
  sInf {k | ∃ A : Finset α, P A ∧ A.card=k}

private theorem least_attained {α : Type*} {P : Finset α → Prop} (existsA : ∃ A, P A) :
    ∃ A : Finset α, P A ∧ A.card=leastCard P := by
  obtain ⟨A,hA⟩ := existsA
  exact Nat.sInf_mem (show {k | ∃ B : Finset α, P B ∧ B.card=k}.Nonempty from ⟨_,A,hA,rfl⟩)

private theorem least_le {α : Type*} {P : Finset α → Prop} {A : Finset α} (h : P A) :
    leastCard P ≤ A.card := Nat.sInf_le ⟨A,h,rfl⟩

theorem minimum_of_budgets {α β : Type*} (P : Finset α → Prop) (Q : Finset β → Prop) (m : ℕ)
    (existsB : ∃ B,Q B)
    (budget : ∀ k : ℕ, (∃ A,P A ∧ A.card≤k) ↔ ∃ B,Q B ∧ m*B.card≤k) :
    leastCard P=m*leastCard Q := by
  obtain ⟨B,good,best⟩ := least_attained existsB
  obtain ⟨A,full,small⟩ := (budget (m*B.card)).mpr ⟨B,good,le_rfl⟩
  apply le_antisymm
  · exact (least_le full).trans (small.trans_eq (congrArg (m*·) best))
  · obtain ⟨D,hD,minimum⟩ := least_attained ⟨A,full⟩
    obtain ⟨F,hF,fit⟩ := (budget D.card).mp ⟨D,hD,le_rfl⟩
    exact (Nat.mul_le_mul_left _ (least_le hF)).trans (fit.trans_eq minimum)

noncomputable def cyclicMinimum (n : ℕ+) : ℕ :=
  leastCard (fun B : Finset (ZMod n) => B+B=univ)

noncomputable def maskedMinimum (M n : ℕ+) (S : Finset (ZMod M)) : ℕ :=
  leastCard (fun A : Finset (ZMod (M.val*n.val)) => A+A=univ ∧ ∀ a∈A, reduction M n a∈S)

theorem cyclic_minimum_formula (M n : ℕ+) (S : Finset (ZMod M)) (cover : S+S=univ)
    (diag : isolatedDoubles S) : maskedMinimum M n S=S.card*cyclicMinimum n := by
  apply minimum_of_budgets
  · exact ⟨univ,by simp⟩
  · intro k
    simpa only [and_assoc] using cyclic_diagonal_budget M n S cover diag k

theorem omitted_ternary_minimum (n : ℕ+) (c : ZMod 3) :
    leastCard (fun A : Finset (ZMod (3*n.val)) => A+A=univ ∧ ∀ a∈A, reduction 3 n a≠c) =
      2*cyclicMinimum n := by
  apply minimum_of_budgets
  · exact ⟨univ,by simp⟩
  · intro k
    simpa only [and_assoc] using omit_ternary_class n c k

#print axioms minimum_of_budgets
#print axioms cyclic_minimum_formula
#print axioms omitted_ternary_minimum
end Green33DiagonalLift
