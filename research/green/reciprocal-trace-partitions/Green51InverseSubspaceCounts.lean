import Green51InverseSubspaceRecurrence

/-! # Sizes of the kernels of binary subspace polynomials -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [Field K] [CharP K 2] [Fintype K]

noncomputable def zeros (s : ℕ) (h : Fin s → K) : Finset K :=
  univ.filter (fun x => subspaceMap s h x=0)

theorem mem_zeros (s : ℕ) (h : Fin s → K) (x : K) :
    x∈zeros s h ↔ subspaceMap s h x=0 := by simp [zeros]

theorem extend_zeros (s : ℕ) (h : Fin (s+1) → K) :
    zeros (s+1) h = zeros s (Fin.tail h) ∪
      (zeros s (Fin.tail h)).image (fun x => x+h 0) := by
  classical
  ext x
  rw [mem_zeros,subspaceMap,mul_eq_zero,mem_union,mem_zeros,mem_image]
  constructor
  · rintro (hx|hx)
    · exact Or.inl hx
    · refine Or.inr ⟨x+h 0,(mem_zeros _ _ _).mpr (by rwa [map_additive]),?_⟩
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  · rintro (hx|⟨y,hy,rfl⟩)
    · exact Or.inl hx
    · right
      rw [map_additive,(mem_zeros _ _ _).mp hy,zero_add,CharTwo.add_self_eq_zero]

theorem kernel_card (s : ℕ) (h : Fin s → K) : (zeros s h).card ≤ 2^s := by
  induction s with
  | zero =>
    have eq : zeros 0 h = {0} := by
      ext x
      rw [mem_zeros,mem_singleton]
      rfl
    simp [eq]
  | succ s ih =>
    rw [extend_zeros]
    have a := card_union_le (zeros s (Fin.tail h)) ((zeros s (Fin.tail h)).image (fun x => x+h 0))
    have b := card_image_le (s := zeros s (Fin.tail h)) (f := fun x => x+h 0)
    have c := ih (Fin.tail h)
    rw [pow_succ]
    omega

theorem regular_cube_zeros (s : ℕ) (h : Fin s → K) (reg : numerator s h≠0) :
    (univ.filter (fun x => cubeSum (fun y : K => y⁻¹) s h x=0)).card ≤ 2^s := by
  apply le_trans (card_le_card (t := zeros s h) ?_) (kernel_card s h)
  intro x hx
  apply (mem_zeros _ _ _).mpr
  by_contra nz
  exact (div_ne_zero reg nz) ((reciprocal_off_kernel s h x nz).symm.trans (mem_filter.mp hx).2)

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.mem_zeros
#print axioms Green51ReciprocalCubes.extend_zeros
#print axioms Green51ReciprocalCubes.kernel_card
#print axioms Green51ReciprocalCubes.regular_cube_zeros
