import Green51GolayWitnesses
import Green51AffineRankTest
import Green51SeventeenNoTens

/-! # A maximal sixteen-point set in the binary eleven-cube -/

open Finset Green50Downsets Green51TenDimensions Green51GolayWitnesses Green51PairedTypes
open Green51PerfectColumns Green51ShortenedColumns Green51ShortenedCompletions Green51SeventeenSpectrum
namespace Green51SixteenMaximal
local notation "V" => Cube 11

def extra : List ℕ := [508,755,874,2021]
def seed : Finset V := rows units ∪ rows extra
def mark : Finset V := rows [0,1,4,32,64,128,256,512,1024,2021]

theorem certificates : seed.card=16 ∧ syndrome seed≠0 ∧
    mark⊆seed ∧ mark.card=10 ∧ syndrome mark=0 := by decide +kernel

theorem avoids : ¬∃p,FlatAt seed p := by
  have large : 5 ≤ seed.card := by rw [certificates.1]; decide
  apply (Green51ElevenDeletions.affine_test seed large).mpr
  refine ⟨avoids_of_certificate extra (by decide +kernel) large,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro T h
  obtain ⟨hT,z⟩ := mem_filter.mp h
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hT
  have eq : T=seed := eq_of_subset_of_card_le sub (by rw [certificates.1,size])
  exact certificates.2.1 (eq ▸ z)

theorem maximal {A : Finset V} (sub : seed⊆A) (avoid : ¬∃p,FlatAt A p) : A=seed := by
  classical
  apply Subset.antisymm _ sub
  intro x hx
  by_contra fresh
  have incl : insert x seed⊆A := insert_subset hx sub
  have safe : ¬∃p,FlatAt (insert x seed) p := fun ⟨p,h⟩ => avoid ⟨p,Green51FlatSections.flat_mono incl h⟩
  have size : (insert x seed).card=17 := by rw [card_insert_of_notMem fresh,certificates.1]
  have ht := Green51ElevenDeletions.no_tens size safe
  have hit : mark∈tens (insert x seed) := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨certificates.2.2.1.trans (subset_insert _ _),certificates.2.2.2.1⟩,certificates.2.2.2.2⟩
  rw [ht] at hit
  exact notMem_empty _ hit

end Green51SixteenMaximal
#print axioms Green51SixteenMaximal.maximal
