import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! # Perfect matchings and nonzero binary tags -/

open Finset
namespace Green51SixBlocks

abbrev Site := Fin 6
abbrev Edge := Fin 5 × Fin 3

def endpoints (i : Edge) : Finset Site :=
  match i with
  | (b, 0) => {5, b.castSucc}
  | (b, 1) => {(b + 1).castSucc, (b - 1).castSucc}
  | (b, _) => {(b + 2).castSucc, (b - 2).castSucc}

theorem endpoints_card : ∀ i : Edge, (endpoints i).card=2 := by decide +kernel
theorem endpoints_injective : Function.Injective endpoints := by
  change ∀ ⦃i j : Edge⦄, endpoints i = endpoints j → i=j
  decide +kernel
theorem fixed_disjoint : ∀ b : Fin 5, ∀ j k : Fin 3, j ≠ k → Disjoint (endpoints (b, j)) (endpoints (b, k)) := by decide +kernel
theorem hit_pair : ∀ a b : Site, a ≠ b → ∃ i : Edge, endpoints i={a, b} := by decide +kernel

abbrev Tag := Fin 2 × Fin 2
abbrev State := Fin 5 × Bool × Fin 3

/-- The three nonzero vectors in the binary plane. -/
def paint : Fin 3 → Tag
  | 0 => (1, 0)
  | 1 => (0, 1)
  | _ => (1, 1)

def tag (x : State) (i : Edge) : Tag :=
  if i.1 ≠ x.1 then 0 else paint ((if x.2.1 then i.2 else 0) + x.2.2)

def localTag (x : State) (mask : Fin 3 → Bool) : Tag :=
  ∑ j, if mask j then tag x (x.1, j) else 0

private def tripleMask (u v w : Bool) : Fin 3 → Bool
  | 0 => u
  | 1 => v
  | _ => w

private theorem local_bits : ∀ b : Fin 5, ∀ u v w : Bool, (u || v || w) = true →
    ∀ t : Tag, t ≠ 0 → ∃ x : State, x.1=b ∧ localTag x (tripleMask u v w)=t := by decide +kernel

theorem local_surjects (b : Fin 5) (mask : Fin 3 → Bool) (hit : ∃ j, mask j=true)
    (t : Tag) (nz : t ≠ 0) : ∃ x : State, x.1=b ∧ localTag x mask=t := by
  have eq : mask = tripleMask (mask 0) (mask 1) (mask 2) := by funext i; fin_cases i <;> rfl
  obtain ⟨i, hi⟩ := hit
  have yes : (mask 0 || mask 1 || mask 2) = true := by
    simp only [Bool.or_eq_true]
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  obtain ⟨x, bx, sum⟩ := local_bits b _ _ _ yes t nz
  exact ⟨x, bx, by simpa only [← eq] using sum⟩

theorem two_nonzero : ∀ t : Tag, ∃ a b : Tag, a ≠ 0 ∧ b ≠ 0 ∧ a + b=t := by decide +kernel

end Green51SixBlocks
#print axioms Green51SixBlocks.Site
#print axioms Green51SixBlocks.Edge
#print axioms Green51SixBlocks.endpoints
#print axioms Green51SixBlocks.endpoints_card
#print axioms Green51SixBlocks.endpoints_injective
#print axioms Green51SixBlocks.fixed_disjoint
#print axioms Green51SixBlocks.hit_pair
#print axioms Green51SixBlocks.Tag
#print axioms Green51SixBlocks.State
#print axioms Green51SixBlocks.paint
#print axioms Green51SixBlocks.tag
#print axioms Green51SixBlocks.localTag
#print axioms Green51SixBlocks.local_surjects
#print axioms Green51SixBlocks.two_nonzero
