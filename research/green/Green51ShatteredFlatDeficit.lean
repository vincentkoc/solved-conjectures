import Green51ShatteredCubeDefect
import Green51ShatteredProjections

/-! # A shattering obstruction to small affine flats -/

open Finset Green53ParityThreshold Green51DownwardDiameter
open scoped Classical Pointwise FinsetFamily symmDiff
namespace Green51Shattering

/-- Every complete coordinate cube of supports gives an affine flat in the actual family. -/
theorem cube_dimension {n : ℕ} {D : Finset (Fin n → F)} {T : Finset (Fin n)}
    (cube : HasCube (supports D) T) :
    T.card ≤ maxCosetDim F (Fin n → F) (D : Set (Fin n → F)) := by
  classical
  obtain ⟨s, ts, all⟩ := cube
  let p := (coord n).symm s
  let L : (Fin n → F) →ₗ[F] (↥(Tᶜ : Finset (Fin n)) → F) :=
    LinearMap.pi fun i => LinearMap.proj i.val
  have rank := L.finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (LinearMap.range L)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, card_compl] at rank le
  have lt_ : T.card ≤ n := by simpa using T.card_le_univ
  have bound : T.card ≤ Module.finrank F L.ker := by omega
  apply bound.trans
  apply le_csSup
  · exact ⟨n, by rintro _ ⟨S, _, rfl⟩; simpa using Submodule.finrank_le S.direction⟩
  refine ⟨AffineSubspace.mk' p L.ker, ?_, by rw [AffineSubspace.direction_mk']⟩
  intro y hy
  have outside (i : Fin n) (off : i ∉ T) : y i = p i := by
    have h := congrFun (LinearMap.mem_ker.mp (AffineSubspace.mem_mk'.mp hy))
      (⟨i,mem_compl.mpr off⟩ : ↥(Tᶜ : Finset (Fin n)))
    exact sub_eq_zero.mp (show y i - p i = 0 from h)
  have sp : coord n p = s := (coord n).apply_symm_apply s
  have sy : s \ (T \ coord n y) = coord n y := by
    ext i
    by_cases hi : i ∈ T
    · simp [mem_sdiff, hi, ts hi]
    · simp only [mem_sdiff, hi, false_and, not_false_eq_true, and_true]
      rw [← sp, coord_eq, coord_eq]
      simp [Green50Sharp.supp, outside i hi]
  have member := all (T \ coord n y) sdiff_subset
  rw [sy] at member
  obtain ⟨x,hx,eq⟩ := mem_map.mp member
  exact (coord n).injective eq ▸ hx

/-- Every failure of a coordinate projection to yield the required flat costs
a power of two in the number of shattered sets. -/
theorem flat_defect {n s : ℕ} (D : Finset (Fin n → F)) {U : Finset (Fin n)}
    (sh : (supports D).Shatters U) (range : s < U.card)
    (small : maxCosetDim F (Fin n → F) (D : Set (Fin n → F)) ≤ s) :
    D.card + 2^(U.card-s-1) ≤ (supports D).shatterer.card := by
  obtain ⟨T,tu,sz⟩ := exists_subset_card_eq (show s+1 ≤ U.card by omega)
  have no : ¬ HasCube (supports D) T := by
    intro h
    have := (cube_dimension h).trans small
    omega
  have charge := cube_defect tu sh no
  simpa [supports, sz, Nat.sub_sub] using charge

/-- The upper bound applies to an arbitrary double, with its shattering excess measured
in the chosen coordinates. -/
theorem double_defect {n s g : ℕ} (A : Finset (Fin n → F))
    (mass : capacity n (s+g) < A.card)
    (small : maxCosetDim F (Fin n → F) (↑(A+A) : Set (Fin n → F)) ≤ s) :
    (A+A).card + 2^g ≤ (supports (A+A)).shatterer.card := by
  classical
  obtain ⟨U, mem, sz⟩ : ∃ U ∈ (supports (A+A)).shatterer, s+g < U.card := by
    by_contra! h
    exact (not_le_of_gt mass) (vc_capacity A (Finset.sup_le h))
  have h := flat_defect (A+A) (mem_shatterer.mp mem) (by omega : s < U.card) small
  have exp : 2^g ≤ 2^(U.card-s-1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Green51Shattering

#print axioms Green51Shattering.cube_dimension
#print axioms Green51Shattering.flat_defect
#print axioms Green51Shattering.double_defect
