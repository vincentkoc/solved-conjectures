import Green51PrivateMatchings
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Disjoint matching families on six-point blocks -/

open Finset Green51CircuitMatching
namespace Green51SixBlocks
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

abbrev Row (ι : Type*) := Σ _b : ι, Edge

def pack (M : ι → Finset Edge) : Finset (Row ι) := univ.sigma M

def IsBlockMatching (T : Finset (Row ι)) : Prop :=
  ∀ b : ι, ∀ e f : Edge, ⟨b, e⟩ ∈ T → ⟨b, f⟩ ∈ T → e ≠ f → Disjoint (endpoints e) (endpoints f)

theorem pack_matching (M : ι → Finset Edge) (h : ∀ b, IsMatching (M b)) : IsBlockMatching (pack M) := by
  intro b e f he hf
  exact h b e (mem_sigma.mp he).2 f (mem_sigma.mp hf).2

theorem matching_subset {M T : Finset (Row ι)} (hm : IsBlockMatching M) (ht : T ⊆ M) : IsBlockMatching T :=
  fun b e f he hf => hm b e f (ht he) (ht hf)

theorem card_pack (M : ι → Finset Edge) : (pack M).card = ∑ b, (M b).card := card_sigma _ _

def Expands (Q : ι → Edge → Finset β) : Prop :=
  ∀ T : Finset (Row ι), IsBlockMatching T → T.card ≤ (bits (fun p : Row ι => Q p.1 p.2) T).card

theorem factor_pack_card (x : ι → State) : (pack (fun b => factor (x b).1)).card = 3 * Fintype.card ι := by
  simp only [card_pack, (factor_eq _).1, sum_const, card_univ, smul_eq_mul, mul_comm]

theorem selected_tag_ne : ∀ x : State, ∀ e ∈ factor x.1, tag x e ≠ 0 := by decide +kernel

end Green51SixBlocks
#print axioms Green51SixBlocks.Row
#print axioms Green51SixBlocks.pack
#print axioms Green51SixBlocks.IsBlockMatching
#print axioms Green51SixBlocks.pack_matching
#print axioms Green51SixBlocks.matching_subset
#print axioms Green51SixBlocks.card_pack
#print axioms Green51SixBlocks.Expands
#print axioms Green51SixBlocks.factor_pack_card
#print axioms Green51SixBlocks.selected_tag_ne
