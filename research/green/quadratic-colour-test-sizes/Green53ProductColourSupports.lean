import Green53CommonColourDoubles

/-! # Doubled product fibres depend on the observed marginal labels -/

open scoped Pointwise

open scoped Pointwise
namespace Green53ColourProducts

variable {ι U V : Type*}

def cell (f : U → V) (y : V) : Set U := {x | f x=y}

def product_map (f : U → V) (x : ι → U) : ι → V := f ∘ x

theorem product_double [Add U] (f : U → V) (y : ι → V) (z : ι → U) :
    z ∈ cell (product_map f) y + cell (product_map f) y ↔
    ∀ i, z i ∈ cell f (y i) + cell f (y i) := by
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩ i
    exact ⟨a i,congrFun ha i,b i,congrFun hb i,rfl⟩
  · intro hit
    choose a ha b hb sum using hit
    exact ⟨a,funext ha,b,funext hb,funext sum⟩

def selected_doubles [Add U] (f : U → V) (Y : Set V) : Set U :=
  {z | ∀ y∈Y, z ∈ cell f y + cell f y}

theorem marginal_intersection [Add U] (f : U → V) (Y : Set (ι → V)) :
    selected_doubles (product_map f) Y =
      {z | ∀ i,z i ∈ selected_doubles f ((fun y => y i) '' Y)} := by
  ext z
  constructor
  · intro hit i y hy
    obtain ⟨v,hv,rfl⟩ := hy
    exact (product_double f v z).mp (hit v hv) i
  · intro hit y hy
    exact (product_double f y z).mpr (fun i => hit i (y i) ⟨y,hy,rfl⟩)

end Green53ColourProducts

#print axioms Green53ColourProducts.cell
#print axioms Green53ColourProducts.product_map
#print axioms Green53ColourProducts.product_double
#print axioms Green53ColourProducts.selected_doubles
#print axioms Green53ColourProducts.marginal_intersection
