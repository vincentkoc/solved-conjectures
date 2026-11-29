import Green53SparseCoordinateUniformity

/-! # Short binary relations and uniform joint coordinate readings -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2

def short_relation_free {n : ℕ} {J : Type*} (a : J → Cube n →ₗ[F] F) (D : ℕ) : Prop :=
  ∀ T : Finset J, T.Nonempty → T.card ≤ D → ∑ j ∈ T, a j ≠ 0

theorem linear_weight_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (g : (I → F) →ₗ[F] F) (y : I → F) :
    g y = ∑ i ∈ univ.filter (fun i => g (Pi.single i 1) ≠ 0), y i := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' y,map_sum]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul]
  by_cases zero : g (Pi.single i 1) = 0
  · simp [zero]
  · have one : g (Pi.single i 1) = 1 := (show ∀ v : F, v≠0 → v=1 from by decide) _ zero
    simp [one]

theorem sparse_onto {n : ℕ} {J : Type*} (a : J → Cube n →ₗ[F] F) {D : ℕ}
    (free : short_relation_free a D) : independent_readings a D := by
  classical
  intro P size
  apply LinearMap.dualMap_injective_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  let T : Finset P := univ.filter fun i => g (Pi.single i 1) ≠ 0
  have vanish (x : Cube n) : g (coordinate_map a P x)=0 := LinearMap.congr_fun hg x
  have empty : T = ∅ := by
    by_contra ne
    let U := T.image Subtype.val
    have small : U.card ≤ D := card_image_le.trans ((by simpa using T.card_le_univ : T.card ≤ P.card).trans size)
    have nonzero := free U ((Finset.nonempty_iff_ne_empty.mpr ne).image _) small
    apply nonzero
    apply LinearMap.ext
    intro x
    change (∑ j ∈ T.image Subtype.val, a j) x = 0
    rw [sum_image (fun _ _ _ _ h => Subtype.ext h),LinearMap.sum_apply]
    exact (linear_weight_expansion g (coordinate_map a P x)).symm.trans (vanish x)
  apply LinearMap.ext
  intro y
  rw [linear_weight_expansion]
  change ∑ i ∈ T, y i = 0
  simp [empty]

end Green53BasisHoles

#print axioms Green53BasisHoles.short_relation_free
#print axioms Green53BasisHoles.linear_weight_expansion
#print axioms Green53BasisHoles.sparse_onto
