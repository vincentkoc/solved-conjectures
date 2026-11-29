import Green51HammingBallCosets

/-! # An even-weight Hamming ball contains a flat of the full even radius -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Green53ParityThreshold Green50Sharp
open scoped Pointwise BigOperators Classical

def parityMap (n : ℕ) : 𝔽₂ n →ₗ[F] F := ∑ j : Fin n, LinearMap.proj j

theorem parity_weight {n : ℕ} (x : 𝔽₂ n) : parityMap n x = ((supp x).card : F) := by
  unfold parityMap
  rw [LinearMap.sum_apply]
  change (∑ j : Fin n, x j) = _
  calc
    _ = ∑ j : Fin n, if x j ≠ 0 then (1:F) else 0 := by
      apply sum_congr rfl
      intro j _
      rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) (x j) with h|h <;> simp [h]
    _ = _ := by rw [← sum_filter]; simp [supp]

theorem even_core_flat {n s : ℕ} (room : 2*s < n) (D : Finset (𝔽₂ n))
    (covers : ∀ x : 𝔽₂ n, 2 ∣ (supp x).card → (supp x).card ≤ 2*s → x ∈ D) :
    2*s ≤ maxCosetDim F (𝔽₂ n) (D : Set (𝔽₂ n)) := by
  obtain ⟨T,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n)))
    (show 2*s+1 ≤ (univ : Finset (Fin n)).card by simpa using room)
  let cut : 𝔽₂ n →ₗ[F] (↥(Tᶜ : Finset (Fin n)) → F) := LinearMap.pi fun i => LinearMap.proj i.val
  let L := cut.prod (parityMap n)
  have rank := L.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range L)
  simp only [Module.finrank_prod,Module.finrank_self,Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe,Fintype.card_fin,card_compl,size] at bound rank
  apply (show 2*s ≤ Module.finrank F L.ker by omega).trans
  apply le_csSup
  · exact ⟨n,by rintro _ ⟨S,_,rfl⟩; simpa using Submodule.finrank_le S.direction⟩
  refine ⟨L.ker.toAffineSubspace,?_,by rw [Submodule.toAffineSubspace_direction]⟩
  intro x hx
  have eq := LinearMap.mem_ker.mp hx
  have zero : parityMap n x = 0 := congrArg Prod.snd eq
  have off : cut x = 0 := congrArg Prod.fst eq
  rw [parity_weight,ZMod.natCast_eq_zero_iff] at zero
  have sub : supp x ⊆ T := by
    intro i hi
    by_contra no
    exact (mem_filter.mp hi).2 (congrFun off (⟨i, mem_compl.mpr no⟩ : ↥(Tᶜ : Finset (Fin n))))
  have h := card_le_card sub
  exact covers x zero (by omega)

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.parityMap
#print axioms Green51SymmetricLayers.parity_weight
#print axioms Green51SymmetricLayers.even_core_flat
