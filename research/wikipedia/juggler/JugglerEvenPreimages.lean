import FormalConjectures.Wikipedia.JugglerConjecture

/-! Even predecessors under the original Juggler map. -/

set_option pp.fullNames true

namespace JugglerConjecture.EvenPreimages

theorem step_of_even {n : ℕ} (hn : Even n) : jugglerStep n = n.sqrt := by
  rw [jugglerStep, if_pos hn, ← Real.sqrt_eq_rpow, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- A set of exactly `m` even predecessors lying in the square-root fiber of `m`. -/
def children (m : ℕ) : Finset ℕ :=
  (Finset.range m).image (fun i => 2 * (m ^ 2 / 2 + 1 + i))

theorem card_children (m : ℕ) : (children m).card = m := by
  unfold children
  rw [Finset.card_image_of_injective _ (fun i j h => by omega), Finset.card_range]

theorem child_bounds {m n : ℕ} (hn : n ∈ children m) :
    m ^ 2 ≤ n ∧ n < (m + 1) ^ 2 ∧ jugglerStep n = m := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
  rw [Finset.mem_range] at hi
  have h₁ : m ^ 2 ≤ 2 * (m ^ 2 / 2 + 1 + i) := by omega
  have h₂ : 2 * (m ^ 2 / 2 + 1 + i) < (m + 1) ^ 2 := by
    rw [show (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 by ring]
    omega
  refine ⟨h₁, h₂, ?_⟩
  rw [step_of_even (even_two_mul _)]
  exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr h₂)) (Nat.le_sqrt'.mpr h₁)

theorem children_disjoint {a b : ℕ} (hab : a ≠ b) : Disjoint (children a) (children b) := by
  rw [Finset.disjoint_left]
  intro n ha hb
  exact hab ((child_bounds ha).2.2.symm.trans (child_bounds hb).2.2)

#print axioms JugglerConjecture.EvenPreimages.step_of_even
#print axioms JugglerConjecture.EvenPreimages.card_children
#print axioms JugglerConjecture.EvenPreimages.child_bounds
#print axioms JugglerConjecture.EvenPreimages.children_disjoint

end JugglerConjecture.EvenPreimages
