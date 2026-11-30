import Green76SeparatedNetProfiles

/-! Amplify a finite strong-net obstruction to a lower bound for
the number of auxiliary sites in a weak net. -/

namespace Green76ReplicatedStrongSeeds

open Finset Green76 Green76TranslatedRectangleNets Green76SeparatedNetProfiles

/-- One external point already incurs the charge `s-1`. The finite strong
lower bound therefore persists as a weighted bound on unrestricted nets. -/
theorem penalize {k s : ℕ} (A : Finset Point)
    (strong : ∀ B ⊆ A, HitsRichRectangles k A B → s ≤ B.card) :
    Forces k (s-1) A.card s := by
  classical
  refine ⟨A,rfl,?_⟩
  intro B hit
  by_cases sub : B ⊆ A
  · exact (strong B sub hit).trans (Nat.le_add_right _ _)
  · obtain ⟨x,hx,out⟩ := Finset.not_subset.mp sub
    have one : 1 ≤ B.card := card_pos.mpr ⟨x,hx⟩
    have aux : 1 ≤ (B \ A).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,out⟩⟩
    have scale : s-1 ≤ (s-1)*(B \ A).card := by simpa using Nat.mul_le_mul_left (s-1) aux
    change s ≤ B.card + (s-1)*(B \ A).card
    omega

/-- Exact finite lower bound, including all remainder sizes and all nets. -/
theorem finite_bound {k s : ℕ} (A : Finset Point)
    (strong : ∀ B ⊆ A, HitsRichRectangles k A B → s ≤ B.card) (n : ℕ) :
    ∃ X : Finset Point, X.card=n ∧ ∀ B, HitsRichRectangles k X B →
      n/A.card*s ≤ B.card + (s-1)*(B \ X).card :=
  replicate (penalize A strong) n

/-- A strong obstruction to the half budget gives a weighted lower bound
whose leading term exceeds half at every sufficiently large input size. -/
theorem excess {n m b e : ℕ} (hm : 0 < m)
    (bound : n/m*(m/2+1) ≤ b + m/2*e) :
    (m+1)*n ≤ 2*m*(b + m/2*e) + m*(m+1) := by
  have split := Nat.div_add_mod n m
  have rem : n%m ≤ m := (Nat.mod_lt n hm).le
  have two : m+1 ≤ 2*(m/2+1) := by omega
  calc
    (m+1)*n = (m+1)*(m*(n/m))+(m+1)*(n%m) := by rw [←Nat.mul_add,split]
    _ ≤ (2*(m/2+1))*(m*(n/m))+(m+1)*m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ two) (Nat.mul_le_mul_left _ rem)
    _ = 2*m*((n/m)*(m/2+1))+m*(m+1) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _

end Green76ReplicatedStrongSeeds

#print axioms Green76ReplicatedStrongSeeds.penalize
#print axioms Green76ReplicatedStrongSeeds.finite_bound
#print axioms Green76ReplicatedStrongSeeds.excess
