import Green51CoordinateOrbits
import Green51EvenLayerExtremizers
import Green51AlternatingLayerExtremizers

/-! # The largest permutation-invariant cube set missing a given even-weight direction -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Green50Downsets Green50Sharp
open scoped Classical Pointwise

def missingSizes {n : ℕ} (z : Cube n) : Set ℕ :=
  {k | ∃ A : Finset (Cube n), PermutationInvariant A ∧ z ∉ A + A ∧ A.card = k}

theorem greatest_transfer {n d b : ℕ} (z : Cube n) (size : (supp z).card = d)
    (h : IsGreatest {u : ℕ | ∃ S ⊆ range (n+1), Avoids n d S ∧ totalWeight (n.choose ·) S = u} b) :
    IsGreatest (missingSizes z) b := by
  constructor
  · obtain ⟨S,_,safe,eq⟩ := h.1
    exact ⟨radial n S,(invariant_iff _).mpr (radial_symm n S),
      (missing_iff S z).mpr (size ▸ safe),(radial_card n S).trans eq⟩
  · rintro k ⟨A,invar,miss,rfl⟩
    have eq := radial_weights ((invariant_iff A).mp invar)
    apply h.2
    refine ⟨weights A,weights_inside A,?_,?_⟩
    · rw [← size]
      apply (missing_iff _ _).mp
      simpa only [eq] using miss
    · rw [← radial_card,eq]

theorem even_direction_capacity (m s : ℕ) (sm : s ≤ m) (z : Cube (2*m))
    (size : (supp z).card = 2*s) : IsGreatest (missingSizes z)
      (ballSum (2*m) s + ballSum (2*m) (min s (2*m+1-3*s))) :=
  greatest_transfer z size (even_maximum m s sm)

theorem odd_direction_capacity (m s : ℕ) (sm : s ≤ m) (z : Cube (2*m+1))
    (size : (supp z).card = 2*s) : IsGreatest (missingSizes z)
      (2*(ballSum (2*m) s + ballSum (2*m) (min (s-1) (2*m+1-3*s)))) :=
  greatest_transfer z size (odd_maximum m s sm)

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.missingSizes
#print axioms Green51SymmetricLayers.greatest_transfer
#print axioms Green51SymmetricLayers.even_direction_capacity
#print axioms Green51SymmetricLayers.odd_direction_capacity
