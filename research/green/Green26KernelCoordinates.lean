import Green26TernaryDifferenceWeights

/-! # Free coordinates for a ternary linear subspace -/

open Finset Green26TernaryDifferenceWeights
open scoped Classical

namespace Green26KernelCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def restrict (W : Submodule F (ι → F)) (J : Finset ι) : W →ₗ[F] (J → F) where
  toFun v i := (v : ι → F) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A smallest separating set of coordinates gives a bijective linear projection. -/
theorem exists_coords (W : Submodule F (ι → F)) :
    ∃ J : Finset ι, Function.Bijective (restrict W J) := by
  classical
  let sep (J : Finset ι) := ∀ v ∈ W, (∀ i ∈ J, v i = 0) → v = 0
  let pool := univ.filter sep
  have hfull : (univ : Finset ι) ∈ pool :=
    mem_filter.mpr ⟨mem_univ _,fun v _ h => funext (fun i => h i (mem_univ _))⟩
  obtain ⟨J,hJ,hmin⟩ := exists_min_image pool card ⟨_,hfull⟩
  have separates : sep J := (mem_filter.mp hJ).2
  refine ⟨J,?_,?_⟩
  · intro u v huv
    have h := separates (u.val-v.val) (W.sub_mem u.property v.property) (by
      intro i hi
      exact sub_eq_zero.mpr (congrFun huv ⟨i,hi⟩))
    exact Subtype.ext (sub_eq_zero.mp h)
  · have witness (j : J) : ∃ v : W, restrict W J v = Pi.single j 1 := by
      have hns : ¬ sep (J.erase j.val) := by
        intro hh
        have hl := hmin _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
        exact (card_erase_lt_of_mem j.property).not_ge hl
      simp only [sep,not_forall] at hns
      push Not at hns
      obtain ⟨v,hv,hzero,hne⟩ := hns
      have hj : v j ≠ 0 := by
        intro hj0
        apply hne (separates v hv ?_)
        intro i hi
        by_cases hij : i = j.val
        · simpa [hij] using hj0
        · exact hzero i (mem_erase.mpr ⟨hij,hi⟩)
      refine ⟨⟨(v j)⁻¹ • v,W.smul_mem _ hv⟩,?_⟩
      funext i
      change (v j)⁻¹ * v i = (Pi.single j (1 : F) : J → F) i
      by_cases hij : i = j
      · subst i
        simp [hj]
      · simp [Pi.single_eq_of_ne hij,
          hzero i.val (mem_erase.mpr ⟨fun hh => hij (Subtype.ext hh),i.property⟩)]
    choose unitVector hunit using witness
    intro y
    refine ⟨∑ i, y i • unitVector i,?_⟩
    rw [map_sum]
    simp_rw [map_smul,hunit]
    ext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]

end Green26KernelCoordinates

#print axioms Green26KernelCoordinates.exists_coords
