import Erdos34PermutationPrefixSums
import Erdos34WeightedProductValues

/-! The classical Erdős–Harzheim reduction for the identity permutation.
Twice each consecutive sum factors inside a square multiplication table. -/

open Finset Erdos34PermutationPrefixSums Erdos34WeightedProductValues

namespace Erdos34IdentityProductTable

theorem triangular (c : ℕ) : 2*(∑ i∈range c,((i:ℤ)+1))=(c:ℤ)*(c+1) := by
  induction c with
  | zero => simp
  | succ c ih => rw [sum_range_succ]; push_cast; linarith

theorem twice_prefix {n : ℕ} (c : Fin (n+1)) :
    2*prefixSum (Equiv.refl _) c=(c.val:ℤ)*(c.val+1) := by
  have im : (before c).image Fin.val=range c.val := by
    ext a
    simp only [mem_image,before,mem_filter,mem_univ,true_and,mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact hi
    · intro ha; exact ⟨⟨a,by omega⟩,ha,rfl⟩
  rw [←triangular,←im,sum_image Fin.val_injective.injOn]
  simp [prefixSum]

theorem doubled_subset (n : ℕ) :
    (Erdos34.consecutiveSums n (Equiv.refl _)).image (fun z => 2*z) ⊆ table (2*n+2) := by
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  have hz' : (z:ℤ)∈values (prefixSum (Equiv.refl (Fin n))) :=
    host_values _ ▸ mem_image_of_mem (fun x : ℕ => (x:ℤ)) hz
  obtain ⟨i,j,h,eq⟩ := mem_values.mp hz'
  have hij : i.val<j.val := h
  have hi := twice_prefix i
  have hj := twice_prefix j
  apply mem_image.mpr
  refine ⟨(j.val-i.val,j.val+i.val+1),mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (by omega)⟩,?_⟩
  change (j.val-i.val)*(j.val+i.val+1)=2*z
  zify [hij.le]
  nlinarith only [hi,hj,eq]

theorem identity_bound (n : ℕ) :
    (Erdos34.consecutiveSums n (Equiv.refl _)).card ≤ (table (2*n+2)).card := by
  have h := card_le_card (doubled_subset n)
  simpa only [card_image_of_injective _ (show Function.Injective (fun z : ℕ => 2*z) by
    intro a b e; change 2*a=2*b at e; omega)] using h

end Erdos34IdentityProductTable
