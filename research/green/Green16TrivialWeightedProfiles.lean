import FormalConjectures.GreensOpenProblems.«16»
import Mathlib

/-! # Trivial collisions for Zhao's weights one, two and three -/

namespace Green16TrivialWeightedProfiles

open Green16

theorem classification (x y z u v w : ℕ) :
    IsTrivialZhaoSolution x y z u v w ↔
      (x=u ∧ y=v ∧ z=w) ∨ (x=y ∧ x=w ∧ u=v ∧ u=z) := by
  constructor
  · intro h
    by_cases same : x=u
    · subst u
      left
      have h1 := h y
      have h2 := h z
      refine ⟨rfl,?_,?_⟩
      · by_contra ne
        split_ifs at h1 <;> omega
      · by_contra ne
        split_ifs at h2 <;> omega
    · right
      have X := h x
      have U := h u
      simp [same,Ne.symm same] at X U
      constructor
      · split_ifs at X <;> omega
      constructor
      · split_ifs at X <;> omega
      constructor <;> split_ifs at U <;> omega
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)
    · exact fun _ => rfl
    · intro a
      split_ifs <;> omega

end Green16TrivialWeightedProfiles

#print axioms Green16TrivialWeightedProfiles.classification
