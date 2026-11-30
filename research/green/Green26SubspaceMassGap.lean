import Green26TernaryChartMass

/-! # A uniform gap for ternary subspaces outside the coordinate subspaces -/

open Finset Green26TernaryDifferenceWeights Green26KernelCoordinates
open scoped Classical

namespace Green26SubspaceMassGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Coordinate (W : Submodule F (ι → F)) : Prop :=
  ∃ J : Finset ι, ∀ v : ι → F, v ∈ W ↔ ∀ i ∉ J, v i = 0

noncomputable def mass (W : Submodule F (ι → F)) : ℕ :=
  ∑ v : W, weight (v : ι → F)

noncomputable def capacity (W : Submodule F (ι → F)) : ℕ :=
  4^(Module.finrank F W) * 2^(Fintype.card ι - Module.finrank F W)

theorem bound (W : Submodule F (ι → F)) :
    mass W ≤ capacity W ∧ (¬ Coordinate W → 4 * mass W ≤ 3 * capacity W) := by
  classical
  obtain ⟨J,hJ⟩ := exists_coords W
  let E := LinearEquiv.ofBijective (restrict W J) hJ
  let f (z : J → F) := (E.symm z).val
  have hf (z : J → F) (i : J) : f z i = z i := congrFun (E.apply_symm_apply z) i
  have hm : mass W = ∑ z, weight (f z) := by
    unfold mass
    exact (E.symm.toEquiv.sum_comp (fun v : W => weight v.val)).symm
  have dimW : Module.finrank F W = #J := by simpa using E.finrank_eq
  have hc : capacity W = 4^#J * 2^#Jᶜ := by rw [capacity,dimW,card_compl]
  rw [hm,hc]
  refine ⟨Green26TernaryChartMass.max_mass J f hf,?_⟩
  intro hnc
  have outside : ∃ j ∉ J, ∃ z, f z j ≠ 0 := by
    by_contra! h
    apply hnc
    refine ⟨J,fun v => ⟨?_,?_⟩⟩
    · intro hv i hi
      let w : W := ⟨v,hv⟩
      have hw := h i hi (E w)
      simpa [f,w] using hw
    · intro hv
      let z : J → F := fun i => v i
      have eqv : f z = v := by
        funext i
        by_cases hi : i ∈ J
        · exact hf z ⟨i,hi⟩
        · rw [h i hi z,hv i hi]
      exact eqv ▸ (E.symm z).property
  obtain ⟨j,hj,z,hz⟩ := outside
  let L : (J → F) →ₗ[F] F := (LinearMap.proj j).comp (W.subtype.comp E.symm.toLinearMap)
  have coeff : ∃ i : J, L (Pi.single i 1) ≠ 0 := by
    by_contra! hall
    have he : L = 0 := by
      apply (Pi.basisFun F J).ext
      intro i
      simpa [Pi.basisFun_apply] using hall i
    apply hz
    change L z = 0
    rw [he]
    rfl
  obtain ⟨i,hi⟩ := coeff
  apply Green26TernaryChartMass.loss J f hf j hj
  convert! Green26CoordinateRestrictionMass.level L i hi 0 using 1
  simp

end Green26SubspaceMassGap

#print axioms Green26SubspaceMassGap.bound
