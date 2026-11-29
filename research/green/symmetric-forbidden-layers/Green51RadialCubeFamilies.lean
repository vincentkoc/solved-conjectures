import Green51HammingLayerSums

/-! # Radial families and their pointwise sumsets in the original binary cube -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Green50Downsets Green50Sharp
open scoped Classical Pointwise BigOperators

def radial (n : ℕ) (S : Finset ℕ) : Finset (Cube n) :=
  univ.filter fun x => (supp x).card ∈ S

def Radial {n : ℕ} (A : Finset (Cube n)) : Prop :=
  ∀ x y : Cube n, (supp x).card = (supp y).card → (x ∈ A ↔ y ∈ A)

def weights {n : ℕ} (A : Finset (Cube n)) : Finset ℕ :=
  A.image fun x => (supp x).card

theorem weights_inside {n : ℕ} (A : Finset (Cube n)) : weights A ⊆ range (n+1) := by
  intro k hk
  obtain ⟨x,_,rfl⟩ := mem_image.mp hk
  have := card_le_univ (supp x)
  simpa only [Fintype.card_fin] using mem_range.mpr (Nat.lt_succ_of_le this)

theorem radial_symm (n : ℕ) (S : Finset ℕ) : Radial (radial n S) := by
  intro x y h
  simp [radial,h]

theorem radial_weights {n : ℕ} {A : Finset (Cube n)} (h : Radial A) :
    radial n (weights A) = A := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp (mem_filter.mp hx).2
    exact (h y x eq).mp hy
  · intro hx
    exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,hx,rfl⟩⟩

theorem layer_card (n i : ℕ) : (univ.filter (fun x : Cube n => (supp x).card = i)).card =
    n.choose i := by
  conv_rhs => rw [show n = (univ : Finset (Fin n)).card by simp, ← card_powersetCard]
  exact card_bij' (fun x _ => supp x) (fun s _ => vectorOf s)
    (fun x hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩)
    (fun s hs => mem_filter.mpr ⟨mem_univ _, by rw [support_vector,(mem_powersetCard.mp hs).2]⟩)
    (fun x _ => vector_support x) (fun s _ => support_vector s)

theorem radial_card (n : ℕ) (S : Finset ℕ) :
    (radial n S).card = totalWeight (n.choose ·) S := by
  unfold radial totalWeight
  simp_rw [← layer_card, sum_card_fiberwise_eq_card_filter]

theorem sum_iff_compatible {n : ℕ} (S : Finset ℕ) (z : Cube n) :
    z ∈ radial n S + radial n S ↔ ∃ i ∈ S, ∃ j ∈ S, Feasible n (supp z).card i j := by
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    exact ⟨_,(mem_filter.mp hx).2,_,(mem_filter.mp hy).2,pair_feasible x y⟩
  · rintro ⟨i,hi,j,hj,ok⟩
    obtain ⟨x,y,wx,wy,sum⟩ := realize_pair z ok
    exact mem_add.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,wx ▸ hi⟩,
      y,mem_filter.mpr ⟨mem_univ _,wy ▸ hj⟩,sum⟩

theorem missing_iff {n : ℕ} (S : Finset ℕ) (z : Cube n) :
    z ∉ radial n S + radial n S ↔ Avoids n (supp z).card S := by
  rw [sum_iff_compatible]
  simp [Avoids]

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.radial
#print axioms Green51SymmetricLayers.Radial
#print axioms Green51SymmetricLayers.weights
#print axioms Green51SymmetricLayers.weights_inside
#print axioms Green51SymmetricLayers.radial_symm
#print axioms Green51SymmetricLayers.radial_weights
#print axioms Green51SymmetricLayers.layer_card
#print axioms Green51SymmetricLayers.radial_card
#print axioms Green51SymmetricLayers.sum_iff_compatible
#print axioms Green51SymmetricLayers.missing_iff
