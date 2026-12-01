import Green49BallCoordinateSections
import Green49NestedWeightSelector

/-! # Optimal Hamming-ball sections from coordinate cosets -/

open Finset
open scoped Classical Pointwise

namespace Green49CoordinateCosetRealization

open Green49CosetInformationSets Green49PartialCosetSlices Green49BallCoordinateSections

/-- Words supported on the information coordinates. -/
def space {n : ℕ} (J : Finset (Fin n)) : Submodule F (𝔽₂ n) :=
  (LinearMap.pi fun i : Outside J => LinearMap.proj (R := F) i.val).ker

theorem mem_space {n : ℕ} (J : Finset (Fin n)) (x : 𝔽₂ n) :
    x ∈ space J ↔ (split J x).2 = 0 := Iff.rfl

/-- The coordinate subspace has exactly as many independent bits as selected coordinates. -/
theorem dimension {n : ℕ} (J : Finset (Fin n)) : Module.finrank F (space J) = J.card := by
  let L := readMap (space J) J
  have inj : Function.Injective L := by
    intro x y eq
    apply Subtype.ext
    apply (split J).injective
    exact Prod.ext eq (((mem_space J _).mp x.property).trans ((mem_space J _).mp y.property).symm)
  have onto : Function.Surjective L := by
    intro u
    have eq := (split J).apply_symm_apply (u,0)
    exact ⟨⟨(split J).symm (u,0), (mem_space J _).mpr (congrArg Prod.snd eq)⟩,
      congrArg Prod.fst eq⟩
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    (LinearEquiv.ofBijective L ⟨inj, onto⟩).finrank_eq

/-- Representatives whose information coordinates vanish. -/
def labels {n : ℕ} (J : Finset (Fin n)) (D : Finset (Outside J → F)) : Finset (𝔽₂ n) :=
  D.image (fun y => (split J).symm (0,y))

theorem labels_card {n : ℕ} (J : Finset (Fin n)) (D : Finset (Outside J → F)) :
    (labels J D).card = D.card := card_image_of_injective _ (fun _ _ h =>
      congrArg Prod.snd ((split J).symm.injective h))

theorem covered_iff {n : ℕ} (J : Finset (Fin n)) (D : Finset (Outside J → F)) (x : 𝔽₂ n) :
    x ∈ (labels J D : Set (𝔽₂ n)) + space J ↔ (split J x).2 ∈ D := by
  constructor
  · rintro ⟨a, ha, w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
    have outside : (split J ((split J).symm (0,y) + w)).2 = y := calc
      _ = (split J ((split J).symm (0,y))).2 + (split J w).2 := rfl
      _ = y := by rw [Equiv.apply_symm_apply, (mem_space J w).mp hw, add_zero]
    rwa [outside]
  · intro hy
    let a := (split J).symm (0,(split J x).2)
    refine ⟨a, mem_image.mpr ⟨_, hy, rfl⟩, x-a, (mem_space J _).mpr ?_, by abel⟩
    change (split J x).2 - (split J ((split J).symm _)).2 = 0
    rw [Equiv.apply_symm_apply, sub_self]

/-- The same family of at most `m` translates attains every radius at once. -/
theorem simultaneous {n : ℕ} (J : Finset (Fin n)) (m : ℕ) :
    ∃ T : Finset (𝔽₂ n), T.card ≤ m ∧ ∀ r : ℕ,
      ((ball n r).filter (fun x => x ∈ (T : Set (𝔽₂ n)) + space J)).card =
        ∑ u : J → F, min m
          (univ.filter (fun y : Outside J → F => weight u + weight y ≤ r)).card := by
  classical
  obtain ⟨D, _, size, count⟩ := Green49NestedWeightSelector.exists_lightest
    (univ : Finset (Outside J → F)) weight m
  refine ⟨labels J D, (labels_card J D) ▸ size, fun r => ?_⟩
  simp_rw [covered_iff]
  rw [card_eq_sum_card_fiberwise (f := read J) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro u _
  rw [fibre_card J r u (fun y => y ∈ D)]
  have sel {j : ℕ} : (univ.filter (fun y : Outside J → F => y ∈ D ∧ weight y ≤ j)) =
      D.filter (fun y => weight y ≤ j) := by ext; simp
  by_cases hu : weight u ≤ r
  · have iff (y : Outside J → F) : weight u + weight y ≤ r ↔ weight y ≤ r-weight u := by omega
    simp_rw [iff]
    rw [sel, count]
  · have empty (y : Outside J → F) : ¬ weight u + weight y ≤ r := by omega
    simp [empty]

end Green49CoordinateCosetRealization

#print axioms Green49CoordinateCosetRealization.dimension
#print axioms Green49CoordinateCosetRealization.covered_iff
#print axioms Green49CoordinateCosetRealization.simultaneous
