import Green53AttainedDerivativeSpaces
import Green53TaggedSelectorDerivatives

/-! # The new derivative image has one or two cosets of the previous space -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ErasedGeometry
open scoped Classical
namespace Green53MaskSpectrum

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

theorem selector_derivative_image (f : U→V) (b : V) (h : U) :
    derivative_values (selector_map f) ((0:F),b,h)=
    (fun v : V => ((0:F),v)) '' (derivative_values f h ∪ (fun v => v+b) '' derivative_values f h) := by
  ext z
  constructor
  · rintro ⟨⟨a,t,x⟩,rfl⟩
    change selector_map f (a,t,x)+selector_map f ((a,t,x)+(0,b,h))∈_
    rw [selector_difference]
    have hx : f x+f (x+h)∈derivative_values f h := ⟨x,rfl⟩
    rcases (show ∀ a : F,a=0 ∨ a=1 from by decide) a with rfl|rfl
    · exact ⟨_,Or.inl hx,by simp [zero_smul]⟩
    · exact ⟨_,Or.inr ⟨_,hx,rfl⟩,by simp⟩
  · rintro ⟨v,(⟨x,rfl⟩|⟨_,⟨x,rfl⟩,rfl⟩),rfl⟩
    · exact ⟨((0:F),0,x),by change selector_map f (0,0,x)+selector_map f ((0,0,x)+(0,b,h))=_;rw [selector_difference,zero_smul,add_zero]⟩
    · exact ⟨((1:F),0,x),by change selector_map f (1,0,x)+selector_map f ((1,0,x)+(0,b,h))=_;rw [selector_difference,one_smul]⟩

theorem coset_union_count [Finite V] (H : Submodule F V) (b : V) :
    Nat.card ((H : Set V) ∪ (fun v => v+b) '' (H : Set V) : Set V) =
      if b∈H then Nat.card H else 2*Nat.card H := by
  classical
  by_cases hb : b∈H
  · rw [if_pos hb,Set.union_eq_left.mpr (show ((fun v => v+b) '' (H : Set V))⊆H from
      fun _ ⟨v,hv,e⟩ => e ▸ H.add_mem hv hb)]
    rfl
  · have dis : Disjoint (H : Set V) ((fun v => v+b) '' (H : Set V)) := by
      apply Set.disjoint_left.mpr
      rintro _ hvb ⟨v,hv,rfl⟩
      exact hb (by simpa only [←add_assoc,ZModModule.add_self,zero_add]
        using H.add_mem hv hvb)
    rw [if_neg hb,Nat.card_coe_set_eq,Set.ncard_union_eq dis,
      Set.ncard_image_of_injective _ (fun _ _ he => add_right_cancel he),two_mul]
    rfl

theorem selector_derivative_count [Finite V] (E : BalancedModel U V) {h : U}
    (zero : (0:V)∈derivative_values E.value h) (b : V) :
    Nat.card (derivative_values (selector_map E.value) ((0:F),b,h)) =
      if b∈derivative_values E.value h then Nat.card (derivative_values E.value h)
      else 2*Nat.card (derivative_values E.value h) := by
  classical
  rw [selector_derivative_image,←Nat.card_congr (Equiv.Set.image _ _ (fun _ _ eq' => congrArg Prod.snd eq'))]
  rw [attained_range E zero]
  exact coset_union_count (LinearMap.range (E.polar h)) b

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.selector_derivative_image
#print axioms Green53MaskSpectrum.coset_union_count
#print axioms Green53MaskSpectrum.selector_derivative_count
