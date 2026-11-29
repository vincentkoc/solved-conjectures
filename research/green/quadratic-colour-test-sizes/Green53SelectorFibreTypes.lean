import Green53ProductColourSupports
import Green53SelectorCommonDirections

/-! # Exact doubled fibres in each half of the quadratic selector -/

open scoped Pointwise

open Green53QuadraticProfiles
open scoped Pointwise
namespace Green53ColourProducts

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

theorem cell_double_iff (f : U → V) (y : V) (z : U) :
    z∈cell f y + cell f y ↔ ∃ x, f x=y ∧ f (x+z)=y := by
  constructor
  · rintro ⟨x,hx,b,hb,e⟩
    change x+b=z at e
    exact ⟨x,hx,by simpa only [← e,← add_assoc,ZModModule.add_self,zero_add] using (show f b=y from hb)⟩
  · rintro ⟨x,hx,hz⟩
    exact ⟨x,hx,x+z,hz,by change x+(x+z)=z;rw [← add_assoc,ZModModule.add_self,zero_add]⟩

theorem zero_difference (f : U → V) (onto : Function.Surjective f) (Y : Set V) :
    (0 : U) ∈ selected_doubles f Y := by
  intro y _
  obtain ⟨x,hx⟩ := onto y
  exact (cell_double_iff f y 0).mpr ⟨x,hx,by rwa [add_zero]⟩

theorem selector_zero_double (f : U → V) (y b : V) (a : F) (h : U) :
    (a,b,h)∈cell (selector_map f) (0,y) + cell (selector_map f) (0,y) ↔
      a=0 ∧ h ∈ cell f y + cell f y := by
  rw [cell_double_iff,cell_double_iff]
  constructor
  · rintro ⟨⟨c,t,x⟩,hc,hp⟩
    have c0 : c=0 := congrArg Prod.fst hc
    have ac : c+a=0 := congrArg Prod.fst hp
    have eq' : a=0 := by simpa [c0] using ac
    exact ⟨eq',x,by simpa [selector_map,c0] using congrArg Prod.snd hc,
      by simpa [selector_map,c0,eq'] using congrArg Prod.snd hp⟩
  · rintro ⟨rfl,x,hx,hz⟩
    exact ⟨(0,0,x),by simp [selector_map,hx],by simp [selector_map,hz]⟩

theorem selector_one_double (f : U → V) (y b : V) (a : F) (h : U) :
    (a,b,h)∈cell (selector_map f) (1,y) + cell (selector_map f) (1,y) ↔
      a=0 ∧ ∃ x, f x+f (x+h)=b := by
  rw [cell_double_iff]
  constructor
  · rintro ⟨⟨c,t,x⟩,hc,hp⟩
    have c1 : c=1 := congrArg Prod.fst hc
    have ac : c+a=1 := congrArg Prod.fst hp
    have eq' : a=0 := add_left_cancel (b:=a) (c:=0) (ac.trans (by simp [c1]))
    have e₁ : f x+t=y := by simpa [selector_map,c1] using congrArg Prod.snd hc
    have e₂ : f (x+h)+(t+b)=y := by simpa [selector_map,c1,eq'] using congrArg Prod.snd hp
    exact ⟨eq',x,by linear_combination (norm := abel) e₁ - e₂ + ZModModule.add_self (f (x+h))⟩
  · rintro ⟨rfl,x,hx⟩
    refine ⟨(1,y-f x,x),?_,?_⟩
    · simp [selector_map]
    · apply Prod.ext (by simp [selector_map])
      change f (x+h)+((1:F)+0) • ((y-f x)+b)=y
      rw [add_zero,one_smul,← hx]
      linear_combination (norm := abel) ZModModule.add_self (f (x+h))

end Green53ColourProducts

#print axioms Green53ColourProducts.cell_double_iff
#print axioms Green53ColourProducts.zero_difference
#print axioms Green53ColourProducts.selector_zero_double
#print axioms Green53ColourProducts.selector_one_double
