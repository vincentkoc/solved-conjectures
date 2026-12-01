import Erdos722GeneratedAnchorCoordinates

/-! Once one interpolation exists, all nonempty fibers over the next
coordinate have the degree over the enlarged source subfield. -/
namespace Erdos722.SublineInterpolation
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Finite K] [Finite L]

omit [Finite K] in
theorem valid_field_count (A : Set K) (f : K →+* L) :
    Nat.card {g : K →+* L // matchesValues A f g}=Module.finrank (Subfield.closure A) K := by
  let S := Subfield.closure A
  let c := f.comp S.subtype
  let : Algebra S L := c.toAlgebra
  have g : K →ₐ[S] L := { f with commutes' := fun _ ↦ rfl }
  rw [anchor_values_count A f (c:=c) (fun _ _ ↦ rfl),
    if_pos (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨g⟩)]

noncomputable def fieldOptions (A : Set K) (f : K →+* L) (x : K) [Fintype L] : Finset L :=
  Finset.univ.filter fun z ↦ ∃ g : K →+* L,matchesValues A f g ∧ g x=z

def value_fiber_equiv (A : Set K) (f g : K →+* L) (ha : matchesValues A f g) (x : K) :
    {h : {h : K →+* L // matchesValues A f h} // h.val x=g x} ≃
      {h : K →+* L // matchesValues (insert x A) g h} where
  toFun h := ⟨h.val.val,fun a mem ↦ by
    rcases Set.mem_insert_iff.mp mem with rfl|aA
    · exact h.prop
    · exact (h.val.prop a aA).trans (ha a aA).symm⟩
  invFun h := ⟨⟨h.val,fun a mem ↦ (h.prop a (Set.mem_insert_of_mem _ mem)).trans (ha a mem)⟩,
    h.prop x (Set.mem_insert x A)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype L]
omit [Finite K] [Finite L] in
theorem option_fiber_count (A : Set K) (f : K →+* L) (x : K) (z : L) :
    Nat.card {h : {h : K →+* L // matchesValues A f h} // h.val x=z}=
      if z∈fieldOptions A f x then Module.finrank (Subfield.closure (insert x A)) K else 0 := by
  split
  · rename_i yes
    obtain ⟨g,ha,rfl⟩ := (Finset.mem_filter.mp yes).2
    rw [Nat.card_congr (value_fiber_equiv A f g ha x),valid_field_count]
  · rename_i no
    have : IsEmpty {h : {h : K →+* L // matchesValues A f h} // h.val x=z} :=
      ⟨fun h ↦ no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.val.val,h.val.prop,h.prop⟩)⟩
    exact Nat.card_of_isEmpty

#print axioms valid_field_count
#print axioms fieldOptions
#print axioms value_fiber_equiv
#print axioms option_fiber_count
end Erdos722.SublineInterpolation
