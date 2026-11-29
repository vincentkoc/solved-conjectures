import Green53ErasedDirectionModel

/-! # Derivative values at a surviving difference form a linear space -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts Green53ErasedGeometry
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

theorem zero_in_derivatives (f : U → V) {Y : Set V} (hit : Y.Nonempty)
    {h : U} (survives : h∈selected_doubles f Y) : (0:V)∈derivative_values f h := by
  obtain ⟨y,hy⟩ := hit
  obtain ⟨x,hx,hz⟩ := (cell_double_iff _ _ _).mp (survives y hy)
  exact ⟨x,by simp [hx,hz,ZModModule.add_self]⟩

theorem attained_range (E : BalancedModel U V) {h : U}
    (zero : (0:V)∈derivative_values E.value h) :
    derivative_values E.value h=(LinearMap.range (E.polar h) : Set V) := by
  obtain ⟨x,eq'⟩ := zero
  change E.value x+E.value (x+h)=0 at eq'
  rw [E.quadratic] at eq'
  have shift : E.value 0+E.value h=E.polar h x := by
    have h' := congrArg (fun z => E.polar h x+z) eq'
    simpa only [←add_assoc,ZModModule.add_self,zero_add,add_zero] using h'
  ext v
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y+x,by change E.polar h (y+x)=E.value y+E.value (y+h);rw [E.quadratic,shift,map_add]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y+x,by change E.value (y+x)+E.value ((y+x)+h)=E.polar h y;rw [E.quadratic,shift,map_add,add_assoc,ZModModule.add_self,add_zero]⟩

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.zero_in_derivatives
#print axioms Green53MaskSpectrum.attained_range
