import Green51SmallNoncanonicalRoots
import Mathlib.Data.Nat.Choose.Bounds

/-! # An explicit upper count for the one-hole rows admitting an additional root -/

open scoped Pointwise

namespace Green51OneHoleRoots
open Finset Green51BoundaryPairs Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def shortSets (α : Type*) [Fintype α] [DecidableEq α] (r : ℕ) :=
  (range (r+1)).biUnion fun i => (univ : Finset α).powersetCard i

theorem shortSets_card (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] (r : ℕ) :
    (shortSets α r).card ≤ (r+1)*(Fintype.card α)^r := by
  apply (card_biUnion_le (s:=range (r+1)) (t:=fun i => (univ : Finset α).powersetCard i)).trans
  have h (i : ℕ) (hi : i∈range (r+1)) : ((univ : Finset α).powersetCard i).card≤(Fintype.card α)^r := by
    rw [card_powersetCard,card_univ]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right Fintype.card_pos (by simpa using hi))
  simpa [Nat.mul_comm] using sum_le_sum h

noncomputable def irregularRows (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (k : ℕ) := (uniqueRows V k).filter fun B => ∃ A : Finset (ZMod 2 × V), A+A=modified B ∧ A∉largest_roots B

theorem irregular_bound (k : ℕ) (pos : 0<k) (large : 1<Fintype.card V) :
    (irregularRows V k).card ≤ (k/4+5)*(2*Fintype.card V)^(k/4+4) := by
  let candidates := shortSets (ZMod 2 × V) (k/4+4)
  have inc : irregularRows V k ⊆ candidates.image (fun A => rows A 0+rows A 1) := by
    intro B hb
    obtain ⟨one,A,root,other⟩ := mem_filter.mp hb
    obtain ⟨sz,u,hu,only⟩ := unique_rows_data pos large B one
    have small := (alternative_size hu only root other).2.2
    rw [sz] at small
    exact mem_image.mpr ⟨A,mem_biUnion.mpr ⟨A.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,
      (root_rows B u hu only A root).1⟩
  have bound := (card_le_card inc).trans card_image_le
  exact bound.trans (by simpa only [candidates,Fintype.card_prod,ZMod.card,Nat.add_assoc] using shortSets_card (ZMod 2 × V) (k/4+4))

end Green51OneHoleRoots

#print axioms Green51OneHoleRoots.shortSets
#print axioms Green51OneHoleRoots.shortSets_card
#print axioms Green51OneHoleRoots.irregularRows
#print axioms Green51OneHoleRoots.irregular_bound
