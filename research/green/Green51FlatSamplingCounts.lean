import Green51FlatSamplingSupport
import Green51WitnessIncidence
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Affine-flat counts under uniform deletion -/

open Finset Green51TenDimensions Green51WitnessIncidence
open scoped Classical Pointwise
namespace Green51FlatDeletions
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

noncomputable def flats (r : ℕ) (A : Finset G) : Finset (Set G) := (familyAt r A).toFinset

/-- Sum the number of surviving flats over all deletions of a fixed size. -/
theorem sampling_identity {A : Finset G} (free : ¬FlatAt A 0) {r : ℕ} (high : 3≤r) (h : ℕ) :
    (∑R∈A.powersetCard h,(flats r (A\R)).card) =
      (flats r A).card*(A.card-2^(r+1)).choose h := by
  classical
  let rel (R : Finset G) (D : Set G) := D⊆↑((A\R)+(A\R))
  have row (R : Finset G) : (flats r A).bipartiteAbove rel R=flats r (A\R) := by
    ext D
    rw [mem_bipartiteAbove]
    change (D∈(familyAt r A).toFinset ∧ _) ↔ D∈(familyAt r (A\R)).toFinset
    simp only [Set.mem_toFinset]
    constructor
    · rintro ⟨⟨p,W,k,eq,_⟩,sub⟩
      exact ⟨p,W,k,eq,sub⟩
    · rintro ⟨p,W,k,eq,sub⟩
      exact ⟨⟨p,W,k,eq,fun _ hz => add_subset_add sdiff_subset sdiff_subset (sub hz)⟩,sub⟩
  have col (D : Set G) (hd : D∈flats r A) :
      ((A.powersetCard h).bipartiteBelow rel D).card=(A.card-2^(r+1)).choose h := by
    obtain ⟨p,W,k,rfl,sub⟩ := (Set.mem_toFinset.mp hd : D∈familyAt r A)
    exact k ▸ sample_flat free W p sub (k ▸ high) h
  calc
    _ = ∑R∈A.powersetCard h,((flats r A).bipartiteAbove rel R).card := by simp only [row]
    _ = ∑D∈flats r A,((A.powersetCard h).bipartiteBelow rel D).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ = _ := by rw [sum_congr rfl col,sum_const,smul_eq_mul]

theorem supersaturation {A : Finset G} (free : ¬FlatAt A 0) {r : ℕ} (high : 3≤r) (h j : ℕ)
    (forced : ∀R∈A.powersetCard h,j≤(flats r (A\R)).card) :
    A.card.choose h*j ≤ (flats r A).card*(A.card-2^(r+1)).choose h := by
  rw [←sampling_identity free high]
  simpa only [sum_const,card_powersetCard,smul_eq_mul] using sum_le_sum forced

end Green51FlatDeletions
#print axioms Green51FlatDeletions.sampling_identity
#print axioms Green51FlatDeletions.supersaturation
