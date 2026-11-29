import Green53SelectorFibreTypes
import Green53ErasedDirectionModel

/-! # Keep or erase the newest type in a triangular quadratic colouring -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts Green53ErasedGeometry
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def with_type (Y : Set V) (keep : Bool) : Set (F × V) :=
  {p | (p.1=0 ∧ p.2∈Y) ∨ (p.1=1 ∧ keep=true)}

theorem with_type_nonempty {Y : Set V} (hit : Y.Nonempty) (keep : Bool) :
    (with_type Y keep).Nonempty := by
  obtain ⟨y,hy⟩ := hit
  exact ⟨(0,y),Or.inl ⟨rfl,hy⟩⟩

theorem section_test (f : U → V) (Y : Set V) (hit : Y.Nonempty) (keep : Bool)
    (a : F) (b : V) (h : U) :
    (a,b,h)∈selected_doubles (selector_map f) (with_type Y keep) ↔
      a=0 ∧ h∈selected_doubles f Y ∧ (keep=true → b∈derivative_values f h) := by
  obtain ⟨y,hy⟩ := hit
  constructor
  · intro all
    have old (v : V) (hv : v∈Y) := (selector_zero_double f v b a h).mp
      (all (0,v) (Or.inl ⟨rfl,hv⟩))
    exact ⟨(old y hy).1,fun v hv => (old v hv).2,fun k =>
      ((selector_one_double f 0 b a h).mp (all (1,0) (Or.inr ⟨rfl,k⟩))).2⟩
  · rintro ⟨rfl,old,test⟩ ⟨c,v⟩ (⟨hc,hv⟩|⟨hc,hk⟩)
    · change c=0 at hc
      subst c
      exact (selector_zero_double f v b 0 h).mpr ⟨rfl,old v hv⟩
    · change c=1 at hc
      subst c
      exact (selector_one_double f v b 0 h).mpr ⟨rfl,test hk⟩

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.with_type
#print axioms Green53MaskSpectrum.with_type_nonempty
#print axioms Green53MaskSpectrum.section_test
