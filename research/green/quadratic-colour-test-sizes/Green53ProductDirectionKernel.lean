import Green53ProductColourSupports

/-! # Surjective projections preserve every common product direction -/

open scoped Pointwise

open scoped Pointwise
namespace Green53ColourProducts

variable {ι U V : Type*}

theorem full_doubles [Add U] (f : U → V) :
    selected_doubles f Set.univ = ⋂ y,cell f y + cell f y := by
  ext z
  simp [selected_doubles]

theorem projected_kernel [Add U] (f : U → V) (Y : Set (ι → V))
    (onto : ∀ i v, ∃ y∈Y,y i=v) :
    selected_doubles (product_map f) Y =
      {z | ∀ i, z i ∈ ⋂ y, cell f y + cell f y} := by
  rw [marginal_intersection]
  have eq' (i : ι) : (fun y => y i) '' Y=Set.univ :=
    Set.eq_univ_of_forall (fun v => onto i v)
  simp only [eq',full_doubles]

theorem padded_kernel [AddCommGroup U] [Module (ZMod 2) U]
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (f : U → V) (L : W →ₗ[ZMod 2] U) (sur : Function.Surjective L) (Y : Set V) :
    selected_doubles (f ∘ L) Y = L ⁻¹' selected_doubles f Y := by
  ext z
  constructor
  · intro hits y hy
    obtain ⟨a,ha,b,hb,sum⟩ := hits y hy
    exact ⟨L a,ha,L b,hb,(L.map_add a b).symm.trans (congrArg L sum)⟩
  · intro hits y hy
    obtain ⟨a,ha,b,hb,sum⟩ := hits y hy
    obtain ⟨x,hx⟩ := sur a
    change a+b=L z at sum
    have eq' : L (z-x)=b := by
      rw [map_sub,hx,← sum]
      simp
    exact ⟨x,by change f (L x)=y; rw [hx]; exact ha,
      z-x,by change f (L (z-x))=y; rw [eq']; exact hb,by change x+(z-x)=z; abel⟩

end Green53ColourProducts

#print axioms Green53ColourProducts.full_doubles
#print axioms Green53ColourProducts.projected_kernel
#print axioms Green53ColourProducts.padded_kernel
