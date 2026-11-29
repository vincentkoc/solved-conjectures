import Green53ProductDirectionKernel

/-! # Binary columns with every component zero or equal to the first column -/

open scoped Pointwise

open scoped Classical
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I V : Type*} [AddCommGroup V] [Module F V]

def column_cone (I V : Type*) [Zero V] : Set (V × (I → V)) :=
  {p | ∀ i, p.2 i=0 ∨ p.2 i=p.1}

theorem cone_zero : (0 : V × (I → V)) ∈ column_cone I V := fun _ => Or.inl rfl

noncomputable def base_slice (v : V) (hv : v≠0) :
    {w : I → V // ∀ i,w i=0 ∨ w i=v} ≃ (I → Bool) where
  toFun w i := decide (w.val i=v)
  invFun b := ⟨fun i => if b i then v else 0,fun i => by cases h : b i <;> simp [h]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    rcases w.property i with e|e <;> simp [e,hv,Ne.symm hv]
  right_inv b := by
    funext i
    cases h : b i <;> simp [h,hv,Ne.symm hv]

theorem cone_card [Fintype I] [Fintype V] :
    Nat.card (column_cone I V) = 1+(Nat.card V-1)*2^(Fintype.card I) := by
  classical
  let a : {p : V × (I → V) // p∈column_cone I V} ≃
      (Σ v : V,{w : I → V // ∀ i,w i=0 ∨ w i=v}) :=
    { toFun := fun p => ⟨p.val.1,p.val.2,p.property⟩
      invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have at_zero : Nat.card {w : I → V // ∀ i,w i=0 ∨ w i=(0:V)}=1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => Subtype.ext (funext fun i => ?_)⟩,⟨⟨0,fun _ => Or.inl rfl⟩⟩⟩
    exact ((a.property i).elim id id).trans ((b.property i).elim id id).symm
  have at_nonzero (v : V) (hv : v≠0) : Nat.card {w : I → V // ∀ i,w i=0 ∨ w i=v}=
      2^(Fintype.card I) := by
    rw [Nat.card_congr (base_slice (I:=I) v hv)]
    simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr a,Nat.card_eq_fintype_card,Fintype.card_sigma]
  have form (v : V) : Fintype.card {w : I → V // ∀ i,w i=0 ∨ w i=v} =
      if v=0 then 1 else 2^(Fintype.card I) := by
    split_ifs with h
    · subst v
      simpa only [Nat.card_eq_fintype_card] using at_zero
    · simpa only [Nat.card_eq_fintype_card] using at_nonzero v h
  simp only [form]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : V)]
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,fun x : {v : V // v≠0} => x.property]

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.column_cone
#print axioms Green53ErasedGeometry.cone_zero
#print axioms Green53ErasedGeometry.base_slice
#print axioms Green53ErasedGeometry.cone_card
