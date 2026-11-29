import Green53ColumnRowRepresentatives

/-! # Losing at most one output per discarded input dimension -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical
variable {J : Type*} [Fintype J]

theorem coordinate_code_injective (b : V J ≃ₗ[F] V J) (L S : Finset J)
    (cover : ∀ j, mask L (row b j)=0 ∨ ∃ k∈S,mask L (row b k)=mask L (row b j)) :
    Function.Injective (fun x:V J =>
      ((fun j : (Lᶜ : Finset J) => x j),fun k:S => b x k)) := by
  classical
  intro x y e
  have a := congrArg Prod.fst e
  have t := congrArg Prod.snd e
  have he : mask L (x-y)=x-y := mask_of_agree L fun j hj =>
    congrFun a ⟨j,mem_compl.mpr hj⟩
  have read (j:J) : form (mask L (row b j)) (x-y)=b (x-y) j := by
    rw [form_mask,he,row_eval]
  apply b.injective
  funext j
  apply sub_eq_zero.mp
  change (b x-b y) j=0
  rw [←map_sub,←read]
  rcases cover j with z | ⟨k,hk,matchrow⟩
  · simp [z,form]
  · rw [←matchrow,read,map_sub]
    exact sub_eq_zero.mpr (congrFun t ⟨k,hk⟩)

theorem retained_card (b : V J ≃ₗ[F] V J) (L S : Finset J)
    (cover : ∀ j, mask L (row b j)=0 ∨ ∃ k∈S,mask L (row b k)=mask L (row b j)) :
    (Sᶜ : Finset J).card ≤ (Lᶜ : Finset J).card := by
  classical
  have h := Fintype.card_le_of_injective _ (coordinate_code_injective b L S cover)
  have two : Fintype.card F=2 := by decide
  simp only [V,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,two] at h
  rw [←pow_add] at h
  have cmp : Fintype.card J ≤ (Lᶜ : Finset J).card+S.card := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  have total := card_compl_add_card S
  omega

theorem basis_representatives (b : V J ≃ₗ[F] V J) (L : Finset J) :
    ∃ S : Finset J, (∀ j∈S,mask L (row b j)≠0) ∧
      Set.InjOn (fun j => mask L (row b j)) S ∧
      (Sᶜ : Finset J).card ≤ (Lᶜ : Finset J).card := by
  obtain ⟨S,nz,inj,cover⟩ := representatives (fun j => mask L (row b j))
  exact ⟨S,nz,inj,retained_card b L S cover⟩
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.coordinate_code_injective
#print axioms Green53ExceptionalColumns.retained_card
#print axioms Green53ExceptionalColumns.basis_representatives
