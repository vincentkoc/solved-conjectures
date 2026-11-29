import Green53ConeAffineDimension

/-! # Sharp flat dimensions inside the binary column cone -/

open scoped Pointwise

open AffineSubspace
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I V : Type*} [AddCommGroup V] [Module F V]

theorem zero_column_flat [Finite V] : ∃ H : Submodule F (V × (I → V)),
    (H : Set _) ⊆ column_cone I V ∧ Module.finrank F H=Module.finrank F V := by
  let L := LinearMap.inl F V (I→V)
  exact ⟨LinearMap.range L,fun _ ⟨v,h⟩ i => h ▸ Or.inl rfl,
    LinearMap.finrank_range_of_inj (f:=L) (fun _ _ h => congrArg Prod.fst h)⟩

def bit_columns (v : V) : (I→F) →ₗ[F] (V × (I→V)) where
  toFun a := (0,fun i => a i • v)
  map_add' a b := by ext i <;> simp [add_smul]
  map_smul' a b := by ext i <;> simp [mul_smul]

theorem bit_columns_injective (v : V) (hv : v≠0) : Function.Injective (bit_columns (I:=I) v) := by
  intro a b h
  funext i
  have e : a i • v=b i • v := congrArg (fun z : V × (I→V) => z.2 i) h
  have cases' : ∀ s : F,s=0 ∨ s=1 := by decide
  rcases cases' (a i) with ha|ha <;> rcases cases' (b i) with hb|hb <;> simp_all

theorem fixed_column_flat [Fintype I] (v : V) (hv : v≠0) :
    ∃ S : AffineSubspace F (V × (I → V)), (S : Set (V × (I→V))).Nonempty ∧
      (S : Set _) ⊆ column_cone I V ∧ Module.finrank F S.direction=Fintype.card I := by
  let L := bit_columns (I:=I) v
  let a : V × (I→V) := (v,0)
  refine ⟨mk' a (LinearMap.range L),⟨a,self_mem_mk' ..⟩,?_,?_⟩
  · intro p hp i
    obtain ⟨b,hb⟩ := mem_mk'.mp hp
    have eq' : L b +ᵥ a=p := by rw [hb,vsub_vadd]
    rw [←eq']
    change b i • v+0=0 ∨ b i • v+0=0+v
    rcases (show ∀ s : F,s=0 ∨ s=1 from by decide) (b i) with h|h <;> simp [h]
  · rw [direction_mk',LinearMap.finrank_range_of_inj (bit_columns_injective v hv)]
    simp

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.zero_column_flat
#print axioms Green53ErasedGeometry.bit_columns
#print axioms Green53ErasedGeometry.bit_columns_injective
#print axioms Green53ErasedGeometry.fixed_column_flat
