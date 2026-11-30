import Mathlib

/-! A balanced family of binary characters has a class where strictly more
than half of any nonempty collection of nontrivial characters are negative. -/

namespace Green47CharacterMajority

open Finset

theorem negative_sum {ι U : Type*} [Fintype U] (one : U) (D : Finset ι) (ne : D.Nonempty)
    (χ : ι → U → ℤ) (balanced : ∀ a∈D, ∑ u, χ a u = 0)
    (identity : ∀ a∈D, χ a one = 1) : ∃ u, (∑ a ∈ D, χ a u) < 0 := by
  classical
  by_contra! fail
  have zero : (∑ u, ∑ a ∈ D, χ a u) = 0 := by
    rw [sum_comm]; exact sum_eq_zero balanced
  have pos : 0 < ∑ a ∈ D, χ a one := by
    rw [sum_congr rfl (fun a ha => identity a ha)]
    simpa using (show (0:ℤ) < D.card by exact_mod_cast card_pos.mpr ne)
  have bound := single_le_sum (s := (univ : Finset U)) (f := fun u => ∑ a ∈ D, χ a u)
    (fun u _ => fail u) (mem_univ one)
  omega

theorem majority {ι U : Type*} [Fintype U] (one : U) (D : Finset ι) (ne : D.Nonempty)
    (χ : ι → U → ℤ) (balanced : ∀ a∈D, ∑ u, χ a u = 0)
    (identity : ∀ a∈D, χ a one = 1) (signs : ∀ a∈D, ∀ u, χ a u=1 ∨ χ a u= -1) :
    ∃ u, D.card < 2*(D.filter (fun a => χ a u= -1)).card := by
  classical
  obtain ⟨u,neg⟩ := negative_sum one D ne χ balanced identity
  refine ⟨u,?_⟩
  have each (a : ι) (ha : a∈D) :
      χ a u = 1 - 2*(if χ a u= -1 then (1:ℤ) else 0) := by
    rcases signs a ha u with h|h <;> simp [h]
  rw [sum_congr rfl each,sum_sub_distrib,←mul_sum] at neg
  simp [sum_boole] at neg
  omega

end Green47CharacterMajority

#print axioms Green47CharacterMajority.negative_sum
#print axioms Green47CharacterMajority.majority
