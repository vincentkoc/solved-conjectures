import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-! # Counting permutations that carry one word to another -/

open Finset
namespace Arxiv.«1609.08688».TypeClasses

/-- A label-preserving bijection is precisely a bijection in each label fiber. -/
def fiberBijections {I J A : Type*} (v : I → A) (w : J → A) :
    {e : I ≃ J // ∀ i, w (e i) = v i} ≃
      ((a : A) → {i // v i = a} ≃ {j // w j = a}) where
  toFun e a := e.val.subtypeEquiv fun i => by rw [e.property i]
  invFun f := ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    rfl
  right_inv f := by
    funext a
    ext i
    rcases i with ⟨i,hi⟩
    subst a
    rfl

/-- All labellings of a fixed word are obtained equally often under permutation.
The fiber size is the product of the factorials of the multiplicities. -/
theorem label_bijection_count {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
    [DecidableEq A] [DecidableEq I] [DecidableEq J]
    (v : I → A) (w : J → A) (e : I ≃ J) (he : ∀ i, w (e i) = v i) :
    Fintype.card {g : I ≃ J // ∀ i, w (g i) = v i} =
      ∏ a, (Fintype.card {j // w j = a}).factorial := by
  classical
  rw [Fintype.card_congr (fiberBijections v w),Fintype.card_pi]
  apply prod_congr rfl
  intro a _
  let f := fiberBijections v w ⟨e,he⟩ a
  exact (Fintype.card_equiv f).trans (congrArg Nat.factorial (Fintype.card_congr f))

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.label_bijection_count
