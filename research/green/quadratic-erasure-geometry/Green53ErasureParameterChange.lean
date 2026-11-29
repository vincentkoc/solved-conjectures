import Green53ErasedDirectionModel

/-! # Transport common differences along changes of binary coordinates -/

open scoped Pointwise

open Green53ColourProducts
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I J V W W' U U' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup U'] [Module F U'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']

def reparam (t : I ≃ J) : (V × (J→V)) ≃ₗ[F] (V × (I→V)) where
  toFun p := (p.1,p.2 ∘ t)
  invFun p := (p.1,p.2 ∘ t.symm)
  left_inv p := by ext <;> simp [Function.comp_def]
  right_inv p := by ext <;> simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reparam_cone (t : I ≃ J) (p : V × (J→V)) :
    reparam t p ∈ column_cone I V ↔ p∈column_cone J V := by
  constructor
  · intro h j
    simpa [reparam,Function.comp_def] using h (t.symm j)
  · exact fun h i => h (t i)

theorem transport_doubles (f : U → W) (e : U ≃ₗ[F] U') (j : W ≃ₗ[F] W') (Y : Set W) (z : U') :
    z∈selected_doubles (fun x => j (f (e.symm x))) (j.symm ⁻¹' Y) ↔ e.symm z∈selected_doubles f Y := by
  constructor
  · intro hit y hy
    obtain ⟨x,v,h⟩ := (cell_double_iff _ _ _).mp (hit (j y) (by simpa using hy))
    exact (cell_double_iff _ _ _).mpr ⟨e.symm x,j.injective v,by simpa only [map_add] using j.injective h⟩
  · intro hit y hy
    obtain ⟨v,rfl⟩ := j.surjective y
    obtain ⟨x,h,hz⟩ := (cell_double_iff _ _ _).mp (hit v (by simpa using hy))
    exact (cell_double_iff _ _ _).mpr ⟨e x,by simp [h],by simp [map_add,hz]⟩

theorem transport_derivative (f : U → W) (e : U ≃ₗ[F] U') (j : W ≃ₗ[F] W') (z : U) :
    derivative_values (fun x => j (f (e.symm x))) (e z) = j '' derivative_values f z := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨_,⟨e.symm x,rfl⟩,?_⟩
    simp only [map_add,LinearEquiv.symm_apply_apply]
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨e x,by simp [map_add]⟩

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.reparam
#print axioms Green53ErasedGeometry.reparam_cone
#print axioms Green53ErasedGeometry.transport_doubles
#print axioms Green53ErasedGeometry.transport_derivative
