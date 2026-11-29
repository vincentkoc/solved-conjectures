import Green53SelectorFibreTypes

/-! # The exact condition for selected quadratic fibres to exclude all nonzero directions -/

open scoped Pointwise

open Green53QuadraticProfiles
open scoped Pointwise
namespace Green53ColourProducts

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

theorem selector_test_criterion [Nontrivial V] (f : U → V) (onto : Function.Surjective f)
    (Y : Set (F × V)) :
    selected_doubles (selector_map f) Y={0} ↔
      selected_doubles f {v | (0,v)∈Y}={0} ∧ ∃ v,(1,v)∈Y := by
  classical
  have onto' : Function.Surjective (selector_map f) := by
    rintro ⟨a,y⟩
    obtain ⟨x,hx⟩ := onto y
    exact ⟨(a,0,x),by simp [selector_map,hx]⟩
  have zero (b : V) (h : U) (old : h∈selected_doubles f {v | (0,v)∈Y})
      (one : (∃ v,(1,v)∈Y) → ∃ x, f x+f (x+h)=b) :
      ((0:F),b,h)∈selected_doubles (selector_map f) Y := by
    rintro ⟨a,y⟩ hy
    rcases (show ∀ c : F, c=0 ∨ c=1 from by decide) a with rfl|rfl
    · exact (selector_zero_double f y b 0 h).mpr ⟨rfl,old y hy⟩
    · exact (selector_one_double f y b 0 h).mpr ⟨rfl,one ⟨y,hy⟩⟩
  constructor
  · intro full
    constructor
    · apply Set.Subset.antisymm _ ((Set.singleton_subset_iff).mpr (zero_difference f onto _))
      intro h hh
      have mem := zero (f 0+f (0+h)) h hh (fun _ => ⟨0,rfl⟩)
      rw [full,Set.mem_singleton_iff] at mem
      exact congrArg (fun p : F × (V × U) => p.2.2) mem
    · by_contra no
      obtain ⟨b,ne⟩ := exists_ne (0 : V)
      have mem := zero b 0 (zero_difference f onto _) (fun hit => (no hit).elim)
      rw [full,Set.mem_singleton_iff] at mem
      exact ne (congrArg (fun p : F × (V × U) => p.2.1) mem)
  · rintro ⟨full,y,hy⟩
    apply Set.Subset.antisymm _ ((Set.singleton_subset_iff).mpr (zero_difference _ onto' Y))
    rintro ⟨a,b,h⟩ hit
    obtain ⟨ha,x,hx⟩ := (selector_one_double f y b a h).mp (hit (1,y) hy)
    have hh : h∈selected_doubles f {v | (0,v)∈Y} := fun v hv =>
      ((selector_zero_double f v b a h).mp (hit (0,v) hv)).2
    rw [full,Set.mem_singleton_iff] at hh
    rw [hh,add_zero,ZModModule.add_self] at hx
    simp [ha,hx.symm,hh]

end Green53ColourProducts

#print axioms Green53ColourProducts.selector_test_criterion
