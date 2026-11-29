import Green53SelectorCommonDirections
import Green53BalancedSelectorFibres

/-! # Common directions as the literal intersection of the doubled colour classes -/

open scoped Pointwise

open scoped Pointwise Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V Z : Type*} [AddCommGroup U] [Module F U] [AddCommGroup Z] [Module F Z]

theorem common_pullback (f : U → V) (L : Z →ₗ[F] U) (sur : Function.Surjective L) :
    common_directions (f ∘ L) = L ⁻¹' common_directions f := by
  ext z
  constructor
  · intro h y
    obtain ⟨b,rfl⟩ := sur y
    obtain ⟨v,hv,hz⟩ := h b
    exact ⟨L v,hv,by simpa only [Function.comp_apply,map_add] using hz⟩
  · intro h y
    obtain ⟨x,hx,hz⟩ := h (L y)
    obtain ⟨v,rfl⟩ := sur x
    exact ⟨v,hx,by simpa only [Function.comp_apply,map_add] using hz⟩

theorem uniform_surjective [Fintype U] [AddCommGroup V] [Module F V] (f : U → V)
    (bal : uniform_fibres f) : Function.Surjective f := by
  intro y
  by_contra! no
  haveI : IsEmpty {x // f x=y} := ⟨fun x => no x.val x.property⟩
  have h := bal y
  simp at h
  exact (Nat.ne_of_gt Fintype.card_pos) h.symm

theorem shared_doubles (f : U → V) (sur : Function.Surjective f) :
    (⋂ y : V, ({x | f x=y} : Set U) + {x | f x=y}) = common_directions f := by
  ext z
  constructor
  · intro all x
    obtain ⟨b,hb,c,hc,e⟩ := Set.mem_iInter.mp all (f x)
    change b+c=z at e
    refine ⟨b,hb,?_⟩
    simpa only [← e,← add_assoc,ZModModule.add_self,zero_add] using (show f c=f x from hc)
  · intro h
    apply Set.mem_iInter.mpr
    intro y
    obtain ⟨x,rfl⟩ := sur y
    obtain ⟨b,hb,hc⟩ := h x
    exact ⟨b,hb,b+z,hc,by change b+(b+z)=z;rw [← add_assoc,ZModModule.add_self,zero_add]⟩

def padding_fibre (f : U → V) (y : V) :
    {p : U × Z // f p.1=y} ≃ {x // f x=y} × Z where
  toFun p := (⟨p.val.1,p.property⟩,p.val.2)
  invFun p := ⟨(p.1.val,p.2),p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.common_pullback
#print axioms Green53QuadraticProfiles.uniform_surjective
#print axioms Green53QuadraticProfiles.shared_doubles
#print axioms Green53QuadraticProfiles.padding_fibre
