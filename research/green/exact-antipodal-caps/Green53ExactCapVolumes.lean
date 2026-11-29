import Green53SingleBallPairBudget
import Mathlib.Data.Finset.Slice

/-! # The exact binomial volume of an antipodal cap -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

def cap_layer (n j : ℕ) := univ.filter fun y : Cube n => (zeros y).card=j

theorem cap_layer_card (n j : ℕ) : (cap_layer n j).card=n.choose j := by
  classical
  have h : (cap_layer n j).card=((univ : Finset (Fin n)).powersetCard j).card := by
    apply card_bij (fun y _ => zeros y)
    · intro y hy
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hy).2⟩
    · intro y _ z _ eqn
      exact zeros_determine n eqn
    · intro S hS
      let y (i : Fin n) : ZMod 2 := if i∈S then 0 else 1
      have eqn : zeros y=S := by ext i; simp [zeros,y]
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,eqn ▸ (mem_powersetCard.mp hS).2⟩,eqn⟩
  simpa using h

theorem near_words_card (n h : ℕ) :
    (near_words n h).card=∑ j∈range h,n.choose j := by
  classical
  have eqn : near_words n h=(range h).biUnion (cap_layer n) := by
    ext y
    simp only [near_words,cap_layer,mem_filter,mem_univ,true_and,mem_biUnion,mem_range]
    change (zeros y).card<h ↔ ∃ j,j<h ∧ (zeros y).card=j
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨j,h,e⟩ => e ▸ h⟩
  rw [eqn,card_biUnion]
  · simp only [cap_layer_card]
  · intro j _ l _ ne
    change Disjoint (cap_layer n j) (cap_layer n l)
    rw [disjoint_left]
    exact fun x hj hl => ne ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hl).2)

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.cap_layer
#print axioms Green53ExactMedianCaps.cap_layer_card
#print axioms Green53ExactMedianCaps.near_words_card
