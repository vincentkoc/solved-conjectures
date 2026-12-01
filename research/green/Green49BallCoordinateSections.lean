import Green49PartialCosetSlices

/-! # Coordinate sections of a binary Hamming ball -/

open Finset
open scoped Classical Pointwise

namespace Green49BallCoordinateSections

open Green49CosetInformationSets Green49PartialCosetSlices

/-- The Hamming weight, allowing arbitrary finite coordinate types. -/
def weight {I : Type*} [Fintype I] (x : I → F) : ℕ := ∑ i, if x i = 0 then 0 else 1

def ball (n r : ℕ) : Finset (𝔽₂ n) := univ.filter (fun x => weight x ≤ r)

abbrev Outside {n : ℕ} (J : Finset (Fin n)) := {i : Fin n // i ∉ J}

/-- Split a word at its information coordinates. -/
def split {n : ℕ} (J : Finset (Fin n)) :
    𝔽₂ n ≃ (J → F) × (Outside J → F) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) (fun _ => F)

/-- Hamming weight is additive across the two coordinate blocks. -/
theorem weight_split {n : ℕ} (J : Finset (Fin n)) (x : 𝔽₂ n) :
    weight x = weight ((split J x).1) + weight ((split J x).2) := by
  classical
  unfold weight
  convert! (Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ J)
    (fun i => if x i = 0 then (0 : ℕ) else 1)).symm using 4

/-- The exact section size, also after imposing a condition on the outside word. -/
theorem fibre_card {n : ℕ} (J : Finset (Fin n)) (r : ℕ) (u : J → F)
    (P : (Outside J → F) → Prop) [DecidablePred P] :
    (((ball n r).filter (fun x => P ((split J x).2))).filter (fun x => read J x = u)).card =
      (univ.filter (fun y : Outside J → F => P y ∧ weight u + weight y ≤ r)).card := by
  classical
  apply card_bij' (fun x _ => (split J x).2) (fun y _ => (split J).symm (u, y))
  · intro x hx
    obtain ⟨hc, hu⟩ := mem_filter.mp hx
    obtain ⟨hb, hp⟩ := mem_filter.mp hc
    change (split J x).1 = u at hu
    have small := (mem_filter.mp hb).2
    rw [weight_split J x, hu] at small
    exact mem_filter.mpr ⟨mem_univ _, hp, small⟩
  · intro y hy
    obtain ⟨hp, small⟩ := (mem_filter.mp hy).2
    obtain eq := (split J).apply_symm_apply (u,y)
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
    · rw [weight_split J _, eq]
      exact small
    · simpa only [eq] using hp
    · exact congrArg Prod.fst eq
  · intro x hx
    have hu : (split J x).1 = u := (mem_filter.mp hx).2
    apply (split J).injective
    rw [Equiv.apply_symm_apply, ← hu]
  · intro y _
    exact congrArg Prod.snd ((split J).apply_symm_apply (u,y))

/-- Each pivot fibre contributes at most the smaller of its ball size and the budget. -/
theorem ball_upper {n : ℕ} (J : Finset (Fin n)) (W : Submodule F (𝔽₂ n))
    (inj : Function.Injective (readMap W J)) (T : Finset (𝔽₂ n)) (r : ℕ) :
    ((ball n r).filter (fun x => x ∈ (T : Set (𝔽₂ n)) + W)).card ≤
      ∑ u : J → F, min T.card
        (univ.filter (fun y : Outside J → F => weight u + weight y ≤ r)).card := by
  have h (u : J → F) := fibre_card J r u (fun _ => True)
  simp at h
  simpa only [h] using truncated_fibre_bound J W inj (ball n r) T

end Green49BallCoordinateSections

#print axioms Green49BallCoordinateSections.weight_split
#print axioms Green49BallCoordinateSections.fibre_card
#print axioms Green49BallCoordinateSections.ball_upper
