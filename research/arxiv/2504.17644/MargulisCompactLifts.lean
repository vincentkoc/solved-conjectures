import MargulisRescaledNorm

/-! Uniform bounds on inverse matrices of representatives above compact sets. -/

open Finset Matrix Set
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

theorem bounded_lifts {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (q : E → X) (oq : IsOpenMap q) (sq : Function.Surjective q)
    (f : E → ℝ) (cf : Continuous f) (K : Set X) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x ∈ K, ∃ e, q e = x ∧ f e < N := by
  let U (n : ℕ) := q '' (f ⁻¹' Iio (n : ℝ))
  have op (n) : IsOpen (U n) := oq _ (isOpen_Iio.preimage cf)
  have cover : K ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨e,rfl⟩ := sq x
    obtain ⟨n,hn⟩ := exists_nat_gt (f e)
    exact mem_iUnion.mpr ⟨n,e,hn,rfl⟩
  have mono : Monotone U := fun _ _ h => image_mono (preimage_mono (Iio_subset_Iio (by exact_mod_cast h)))
  obtain ⟨N,hN⟩ := hK.elim_directed_cover U op cover mono.directed_le
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨e,he,eq⟩ := hN hx
  exact ⟨e,eq,he⟩

abbrev intLattice (n : ℕ) : Subgroup (SL(n,ℝ)) :=
  Subgroup.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ⊤

def inverseBudget {n : ℕ} (g : SL(n,ℝ)) : ℝ :=
  ∑ i, ∑ j, |(g⁻¹ : SL(n,ℝ)).val i j|

theorem compact_lifts {n : ℕ} (K : Set (SL(n,ℝ) ⧸ intLattice n)) (hK : IsCompact K) :
    ∃ N : ℕ, ∀ x ∈ K, ∃ g : SL(n,ℝ), QuotientGroup.mk g = x ∧ inverseBudget g < N := by
  apply bounded_lifts (QuotientGroup.mk (s := intLattice n)) QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective _ _ _ hK
  unfold inverseBudget
  fun_prop

#print axioms Margulis.ProductMinimum.bounded_lifts
#print axioms Margulis.ProductMinimum.compact_lifts

end Margulis.ProductMinimum
