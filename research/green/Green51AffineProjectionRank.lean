import Green51ShatteringExtremality

/-! # Coordinate projections of actual affine flats -/

open Finset Green53ParityThreshold Green51DownwardDiameter
open scoped Classical Pointwise FinsetFamily symmDiff
namespace Green51Shattering

/-- Restricting to a suitable set of coordinates is a bijection on any binary subspace. -/
theorem information_set {n : ℕ} (W : Submodule F (Fin n → F)) :
    ∃ T : Finset (Fin n), T.card = Module.finrank F W ∧
      Function.Bijective (fun (w : W) (i : T) => w.val i) := by
  classical
  let separates (T : Finset (Fin n)) := ∀ w : W, (∀ i ∈ T, w.val i = 0) → w = 0
  let candidates := univ.filter separates
  have full : univ ∈ candidates := by
    apply mem_filter.mpr
    exact ⟨mem_univ _, fun w h => Subtype.ext (funext fun i => h i (mem_univ _))⟩
  obtain ⟨T, ht, least⟩ := exists_min_image candidates card ⟨univ,full⟩
  have sep := (mem_filter.mp ht).2
  let L : W →ₗ[F] (T → F) := (LinearMap.pi fun i : T => LinearMap.proj i.val).comp W.subtype
  have injective : Function.Injective L := (injective_iff_map_eq_zero L).mpr (by
    intro w h; apply sep w
    intro i hi; exact congrFun h (⟨i,hi⟩ : T))
  have units (i : T) : ∃ w : W, L w = Pi.single i 1 := by
    have fail : ¬ separates (T.erase i.val) := by
      intro ok
      have minimal := least _ (mem_filter.mpr ⟨mem_univ _,ok⟩)
      exact (card_erase_lt_of_mem i.property).not_ge minimal
    change ¬ ∀ w : W, (∀ j ∈ T.erase i.val, w.val j = 0) → w = 0 at fail
    push_neg at fail
    obtain ⟨w, zeros, nz⟩ := fail
    have bit : w.val i.val ≠ 0 := by
      intro bad
      apply nz
      apply sep w
      intro j hj
      by_cases equal : j = i.val
      · simpa [equal] using bad
      · exact zeros j (mem_erase.mpr ⟨equal,hj⟩)
    have one : w.val i.val = 1 :=
      (show ∀ b : ZMod 2, b ≠ 0 → b = 1 by decide) _ bit
    refine ⟨w, ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simpa [L] using one
    · have off : j.val ≠ i.val := fun eq => h (Subtype.ext eq)
      simpa [L,Pi.single_eq_of_ne h] using zeros j.val (mem_erase.mpr ⟨off,j.property⟩)
  choose e he using units
  have onto : Function.Surjective L := by
    intro v
    refine ⟨∑ i : T, v i • e i, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, he]
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have dims := (LinearEquiv.ofBijective L ⟨injective,onto⟩).finrank_eq
  exact ⟨T, by simpa using dims.symm, injective, onto⟩


theorem dimension_le_vc {n : ℕ} (D : Finset (Fin n → F)) :
    maxCosetDim F (Fin n → F) (D : Set (Fin n → F)) ≤ (supports D).vcDim := by
  classical
  unfold maxCosetDim
  apply csSup_le
  · use 0, ⊥; simp
  rintro k ⟨V, sub, rfl⟩
  by_cases empty : V = ⊥
  · subst V
    rw [AffineSubspace.direction_bot,finrank_bot]
    exact Nat.zero_le _
  obtain ⟨p,hp⟩ := (AffineSubspace.nonempty_iff_ne_bot V).mpr empty
  obtain ⟨T, dim, _, onto⟩ := information_set V.direction
  rw [← dim]
  apply Shatters.card_le_vcDim
  intro t ht
  obtain ⟨w, hw⟩ := onto (fun i : T => (if i.val ∈ t then 1 else 0) - p i.val)
  let y := w.val + p
  have hy : y ∈ D := sub (V.vadd_mem_of_mem_direction w.property hp)
  refine ⟨coord n y, mem_map.mpr ⟨y,hy,rfl⟩, ?_⟩
  ext i
  by_cases h : i ∈ T
  · have obs := congrFun hw (⟨i,h⟩ : T)
    have bit : y i = if i ∈ t then 1 else 0 := by
      change w.val i + p i = _
      rw [show w.val i = (if i ∈ t then 1 else 0)-p i from obs, sub_add_cancel]
    by_cases hit : i ∈ t <;> simp [coord_eq, Green50Sharp.supp, h, bit, hit]
  · have missing : i ∉ t := fun hi => h (ht hi)
    simp [h, missing]

theorem extremal_dimension {n : ℕ} (D : Finset (Fin n → F)) (ext : Extremal D) :
    maxCosetDim F (Fin n → F) (D : Set (Fin n → F)) = (supports D).vcDim := by
  apply le_antisymm (dimension_le_vc D)
  apply Finset.sup_le
  intro U mem
  by_contra! small
  have h := flat_defect D (mem_shatterer.mp mem) small le_rfl
  rw [show (supports D).shatterer.card = D.card from ext] at h
  have pos : 0 < 2^(U.card - maxCosetDim F (Fin n → F) (D : Set (Fin n → F)) - 1) := by positivity
  omega

end Green51Shattering

#print axioms Green51Shattering.information_set
#print axioms Green51Shattering.dimension_le_vc
#print axioms Green51Shattering.extremal_dimension
