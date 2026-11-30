import Mathlib

/-! The largest unrestricted eighth-power root of a fourth power has an
exact product law on Cartesian powers in arbitrary groups. -/

namespace Green29CartesianRootCapacity

open Finset
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

def cart (d : ℕ) (A : Finset G) : Finset (Fin d → G) :=
  Fintype.piFinset fun _ => A

theorem card_cart (d : ℕ) (A : Finset G) : (cart d A).card=A.card^d :=
  Fintype.card_piFinset_const _ _

theorem cart_pow (d : ℕ) (A : Finset G) (n : ℕ) : (cart d A)^n=cart d (A^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact (Fintype.piFinset_singleton (fun _ : Fin d => (1:G))).symm
  | succ n ih =>
    rw [pow_succ,pow_succ,ih]
    exact (Fintype.piFinset_mul (fun _ : Fin d => A^n) (fun _ => A)).symm

/-- Maximum cardinality of any finite `S` with `S^8 ⊆ A^4`. -/
noncomputable def capacity (A : Finset G) : ℕ :=
  sSup {l : ℕ | ∃ S : Finset G, S.card=l ∧ S^8 ⊆ A^4}

theorem bounded (A : Finset G) : BddAbove {l : ℕ | ∃ S : Finset G, S.card=l ∧ S^8 ⊆ A^4} := by
  refine ⟨(A^4).card,?_⟩
  rintro _ ⟨S,rfl,h⟩
  exact (card_le_card_pow (by decide : (8:ℕ) ≠ 0)).trans (card_le_card h)

theorem attained (A : Finset G) : ∃ S : Finset G, S.card=capacity A ∧ S^8 ⊆ A^4 := by
  let D := {l : ℕ | ∃ S : Finset G, S.card=l ∧ S^8 ⊆ A^4}
  have nonempty : D.Nonempty := ⟨0,∅,by simp,by simp⟩
  have finite : D.Finite := (Set.finite_Iic (A^4).card).subset (by
    rintro _ ⟨S,rfl,h⟩
    exact (card_le_card_pow (by decide : (8:ℕ) ≠ 0)).trans (card_le_card h))
  exact nonempty.csSup_mem finite

theorem maximal {A S : Finset G} (h : S^8 ⊆ A^4) : S.card ≤ capacity A :=
  le_csSup (bounded A) ⟨S,rfl,h⟩

theorem capacity_cart (A : Finset G) (d : ℕ) : capacity (cart d A) = (capacity A)^d := by
  classical
  apply le_antisymm
  · obtain ⟨S,card,root⟩ := attained (cart d A)
    let slice (i : Fin d) := S.image (Pi.evalMonoidHom (fun _ : Fin d => G) i)
    have localBound (i : Fin d) : (slice i).card ≤ capacity A := by
      apply maximal
      unfold slice
      rw [←image_pow]
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have good := root hx
      rw [cart_pow] at good
      exact Fintype.mem_piFinset.mp good i
    have sub : S ⊆ Fintype.piFinset slice := by
      intro x hx
      exact Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ hx)
    rw [←card]
    calc
      _ ≤ _ := card_le_card sub
      _ = ∏ i, (slice i).card := Fintype.card_piFinset _
      _ ≤ ∏ _ : Fin d, capacity A := prod_le_prod' fun i _ => localBound i
      _ = _ := by simp
  · obtain ⟨S,sz,root⟩ := attained A
    have incl : (cart d S)^8 ⊆ (cart d A)^4 := by
      rw [cart_pow,cart_pow]
      intro x hx
      exact Fintype.mem_piFinset.mpr fun i => root (Fintype.mem_piFinset.mp hx i)
    simpa [card_cart,sz] using maximal incl

end Green29CartesianRootCapacity

#print axioms Green29CartesianRootCapacity.cart
#print axioms Green29CartesianRootCapacity.card_cart
#print axioms Green29CartesianRootCapacity.cart_pow
#print axioms Green29CartesianRootCapacity.capacity
#print axioms Green29CartesianRootCapacity.bounded
#print axioms Green29CartesianRootCapacity.attained
#print axioms Green29CartesianRootCapacity.maximal
#print axioms Green29CartesianRootCapacity.capacity_cart
