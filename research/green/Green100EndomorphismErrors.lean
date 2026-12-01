import Green100ShiftAdditivityTests

/-! Two independent coordinates determine an additive test. Separating
tests by the first erroneous entry improves the union bound by two
quadratic terms. -/

open Finset Green100ShiftAdditivityTests

namespace Green100EndomorphismErrors

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def errors (σ : G → G) (T : G →+ G) : Finset G :=
  open Classical in univ.filter (fun x => σ x≠T x)

def shear : (G×G) ≃ (G×G) where
  toFun uv := (uv.1,uv.1+uv.2)
  invFun uw := (uw.1,uw.2-uw.1)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; ext <;> simp

theorem rejection_bound (σ : G → G) (T : G →+ G) :
    (failures σ).card + 2*(errors σ T).card^2 ≤ 3*(errors σ T).card*Fintype.card G := by
  classical
  let B := errors σ T
  let W : Finset (G×G) := univ.filter (fun uv => uv.1 ∉ B ∧ uv.1+uv.2∈B)
  have wc : W.card=(Bᶜ ×ˢ B).card := by
    apply card_equiv shear
    intro uv
    simp [W,shear]
  have cover : failures σ ⊆ (B ×ˢ univ) ∪ (Bᶜ ×ˢ B) ∪ W := by
    rintro ⟨u,v⟩ h
    by_cases hu : u∈B
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hu,mem_univ _⟩))
    by_cases hv : v∈B
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_compl.mpr hu,hv⟩))
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,hu,?_⟩
    by_contra hm
    have eu : σ u=T u := by simpa [B,errors] using hu
    have ev : σ v=T v := by simpa [B,errors] using hv
    have es : σ (u+v)=T (u+v) := by simpa [B,errors] using hm
    exact (mem_filter.mp h).2 (by simp [es,eu,ev])
  have h := (card_le_card cover).trans (card_union_le _ _)
  have h' := card_union_le (B ×ˢ (univ : Finset G)) (Bᶜ ×ˢ B)
  rw [wc,card_product,card_compl] at h
  simp only [card_product,card_univ,card_compl] at h'
  have sub := Nat.sub_add_cancel (card_le_univ B)
  change (failures σ).card+2*B.card^2≤3*B.card*Fintype.card G
  nlinarith only [h,h',congrArg (fun k : ℕ => k*B.card) sub]

end Green100EndomorphismErrors
