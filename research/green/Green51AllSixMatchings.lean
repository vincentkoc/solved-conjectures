import Green51PrivateMatchings

/-! # All perfect matchings and independent tags on six vertices -/

open Finset Green51SixBlocks
namespace Green51MatchingFrequency

abbrev Factor := Fin 15
abbrev Palette := Fin 3 × Fin 3 × Fin 3
abbrev Assignment := Factor × Palette

private def triple {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | _ => c

def edgeAt : Factor → Fin 3 → Edge
  | 0 => triple (0, 0) (0, 1) (0, 2)
  | 1 => triple (0, 0) (1, 2) (4, 2)
  | 2 => triple (0, 0) (2, 1) (3, 1)
  | 3 => triple (0, 1) (1, 1) (3, 0)
  | 4 => triple (0, 1) (2, 0) (4, 1)
  | 5 => triple (0, 2) (1, 0) (2, 2)
  | 6 => triple (0, 2) (3, 2) (4, 0)
  | 7 => triple (1, 0) (1, 1) (1, 2)
  | 8 => triple (1, 0) (3, 1) (4, 1)
  | 9 => triple (1, 1) (2, 1) (4, 0)
  | 10 => triple (1, 2) (2, 0) (3, 2)
  | 11 => triple (2, 0) (2, 1) (2, 2)
  | 12 => triple (2, 2) (3, 0) (4, 2)
  | 13 => triple (3, 0) (3, 1) (3, 2)
  | _ => triple (4, 0) (4, 1) (4, 2)

def matching (b : Factor) : Finset Edge := univ.image (edgeAt b)

theorem factors : ∀ b : Factor, (matching b).card=3 ∧ IsMatching (matching b) := by
  unfold IsMatching
  decide +kernel

theorem edge_count : ∀ e : Edge, (univ.filter (fun b => e ∈ matching b)).card=3 := by decide +kernel
theorem union_count : ∀ e f : Edge, e ≠ f → 5 ≤ (univ.filter fun b => e ∈ matching b ∨ f ∈ matching b).card := by decide +kernel

def tint (r : Palette) (j : Fin 3) : Tag := paint (triple r.1 r.2.1 r.2.2 j)

def signal3 (mask : Fin 3 → Bool) (pal : Palette) : Tag :=
  ∑ j, if mask j then tint pal j else 0

def multiplicity (mask : Fin 3 → Bool) (t : Tag) : ℕ :=
  (univ.filter (fun r : Palette => signal3 mask r=t)).card

private theorem three_counts : ∀ u v w : Bool, ∀ t : Tag, t ≠ 0 →
    let mask := triple u v w
    multiplicity mask t = multiplicity mask (1, 0) ∧
    ((u || v || w) = true → 6 ≤ multiplicity mask t) ∧
    ((univ.filter fun j => mask j=true).card=1 → multiplicity mask t=9) := by decide +kernel

theorem tint_counts (mask : Fin 3 → Bool) (t : Tag) (ht : t ≠ 0) :
    multiplicity mask t = multiplicity mask (1, 0) ∧
    ((∃ j, mask j=true) → 6 ≤ multiplicity mask t) ∧
    ((univ.filter fun j => mask j=true).card=1 → multiplicity mask t=9) := by
  have eq : triple (mask 0) (mask 1) (mask 2) = mask := by funext j; fin_cases j <;> rfl
  have h := three_counts (mask 0) (mask 1) (mask 2) t ht
  dsimp only at h
  rw [eq] at h
  refine ⟨h.1,?_, h.2.2⟩
  rintro ⟨j, hj⟩
  apply h.2.1
  simp only [Bool.or_eq_true]
  fin_cases j
  · exact Or.inl (Or.inl hj)
  · exact Or.inl (Or.inr hj)
  · exact Or.inr hj

end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.Factor
#print axioms Green51MatchingFrequency.Palette
#print axioms Green51MatchingFrequency.Assignment
#print axioms Green51MatchingFrequency.edgeAt
#print axioms Green51MatchingFrequency.matching
#print axioms Green51MatchingFrequency.factors
#print axioms Green51MatchingFrequency.edge_count
#print axioms Green51MatchingFrequency.union_count
#print axioms Green51MatchingFrequency.tint
#print axioms Green51MatchingFrequency.signal3
#print axioms Green51MatchingFrequency.multiplicity
#print axioms Green51MatchingFrequency.tint_counts
