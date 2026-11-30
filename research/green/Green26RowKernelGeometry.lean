import Green26SubspaceMassGap

/-! # Row kernels of a change of ternary basis -/

open Finset Green26TernaryDifferenceWeights Green26KernelCoordinates Green26SubspaceMassGap
open scoped Classical

namespace Green26RowKernelGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Frame (ι : Type*) := (ι → F) ≃ₗ[F] (ι → F)

def rows (L : Frame ι) (T : Finset ι) : (ι → F) →ₗ[F] (T → F) where
  toFun x i := L x i
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

abbrev kernel (L : Frame ι) (T : Finset ι) := LinearMap.ker (rows L T)

def entry (L : Frame ι) (i j : ι) := L (Pi.single j 1) i

noncomputable def support (L : Frame ι) (T : Finset ι) : Finset ι :=
  univ.filter fun j => ∃ i ∈ T, entry L i j ≠ 0

omit [Fintype ι] in
theorem onto (L : Frame ι) (T : Finset ι) : Function.Surjective (rows L T) := by
  classical
  intro y
  let x (i : ι) := if h : i ∈ T then y ⟨i,h⟩ else 0
  refine ⟨L.symm x,?_⟩
  funext i
  change L (L.symm x) i = y i
  simp [x,i.property]

theorem dim_kernel (L : Frame ι) (T : Finset ι) :
    #T + Module.finrank F (kernel L T) = Fintype.card ι := by
  have h := (rows L T).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto L T)] at h
  simpa using h

theorem cap (L : Frame ι) (T : Finset ι) :
    capacity (kernel L T) = 2^#T * 4^#Tᶜ := by
  have h := dim_kernel L T
  have h' := card_compl_add_card T
  have a : Module.finrank F (kernel L T) = #Tᶜ := by omega
  have b : Fintype.card ι - Module.finrank F (kernel L T) = #T := by omega
  rw [capacity,b,a,mul_comm]

/-- Every selected row is supported on the complement of any free coordinate
set for a coordinate kernel. -/
theorem coordinate_support (L : Frame ι) (T : Finset ι) (hc : Coordinate (kernel L T)) :
    #(support L T) ≤ #T := by
  classical
  obtain ⟨J,hJ⟩ := hc
  have hproj : Function.Injective (restrict (kernel L T) J) := by
    intro u v h
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · exact congrFun h ⟨i,hi⟩
    · rw [(hJ _).mp u.property i hi,(hJ _).mp v.property i hi]
  have hdim : Module.finrank F (kernel L T) ≤ #J := by
    simpa using LinearMap.finrank_le_finrank_of_injective hproj
  have sub : support L T ⊆ Jᶜ := by
    intro j hj
    obtain ⟨i,hi,hij⟩ := (mem_filter.mp hj).2
    apply mem_compl.mpr
    intro hjJ
    have hunit : Pi.single j 1 ∈ kernel L T := by
      apply (hJ _).mpr
      intro k hk
      have hkj : k ≠ j := fun h => hk (h.symm ▸ hjJ)
      exact Pi.single_eq_of_ne hkj _
    have hrow := congrFun (LinearMap.mem_ker.mp hunit) ⟨i,hi⟩
    exact hij hrow
  have hcard := card_le_card sub
  have hrank := dim_kernel L T
  have h' := card_compl_add_card J
  omega

end Green26RowKernelGeometry

#print axioms Green26RowKernelGeometry.onto
#print axioms Green26RowKernelGeometry.dim_kernel
#print axioms Green26RowKernelGeometry.cap
#print axioms Green26RowKernelGeometry.coordinate_support
