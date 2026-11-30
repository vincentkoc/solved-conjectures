import Green51PairMaskInventory
import Green51ShellRepresentationCount

/-! # Subset masks and ordered representations on a fixed cardinality slice -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers
namespace Green51UniformSliceSpectrum
open scoped Classical Pointwise

noncomputable def subset_mask (V : Type*) [Fintype V] : Finset V ≃ (V→Bool) where
  toFun A x := decide (x∈A)
  invFun f := univ.filter (fun x => f x=true)
  left_inv A := by ext x;simp
  right_inv f := by funext x;simp

theorem subset_mask_size {V : Type*} [Fintype V] (A : Finset V) :
    mask_size (subset_mask V A)=A.card := by
  classical
  simp only [mask_size,subset_mask,Equiv.coe_fn_mk]
  calc _ = ∑ x : V, if x∈A then 1 else 0 := by
              apply sum_congr rfl
              intro x _
              by_cases h : x∈A <;> simp [h]
       _ = _ := by simp

theorem subset_mask_reps {n : ℕ} (A : Finset (Cube n)) (a : Cube n) :
    mask_reps (subset_mask _ A) a=(representatives A a).card := by
  classical
  unfold mask_reps
  calc _ = ∑ x : Cube n, if x∈representatives A a then 1 else 0 := by
              apply sum_congr rfl
              intro x _
              by_cases h : x∈A <;> by_cases j : x+a∈A <;>
                simp_all [subset_mask,representatives,add_comm x a]
       _ = _ := by simp

theorem subset_weight_identity {n : ℕ} {R : Type*} [CommSemiring R] (a b : Cube n) (z u v : R) :
    (∑ A : Finset (Cube n), z^A.card*u^(representatives A a).card*v^(representatives A b).card)=
      ∑ f : Cube n→Bool, z^(mask_size f)*u^(mask_reps f a)*v^(mask_reps f b) := by
  apply Fintype.sum_equiv (subset_mask _)
  intro A
  rw [subset_mask_size,subset_mask_reps,subset_mask_reps]

end Green51UniformSliceSpectrum

#print axioms Green51UniformSliceSpectrum.subset_mask
#print axioms Green51UniformSliceSpectrum.subset_mask_size
#print axioms Green51UniformSliceSpectrum.subset_mask_reps
#print axioms Green51UniformSliceSpectrum.subset_weight_identity
