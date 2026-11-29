import Green53SelectorCommonDirections
import Green53BalancedSelectorFibres
import Green53SelectorPolar

/-! # Balanced quadratic maps whose fibres share only the zero difference -/

open scoped Pointwise

namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V U' V' : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup U'] [Module F U'] [AddCommGroup V'] [Module F V']

structure BalancedModel (U V : Type*) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] where
  value : U → V
  polar : U →ₗ[F] U →ₗ[F] V
  quadratic : ∀ a x, value x + value (x+a) = polar a x + (value 0 + value a)
  balanced : uniform_fibres value
  trivial : common_directions value ⊆ {0}
  zero_fibre : ∃ H : Submodule F U, ∀ x, value x=0 ↔ x∈H

def transport_balanced (E : BalancedModel U V) (e : U ≃ₗ[F] U') (j : V ≃ₗ[F] V') :
    BalancedModel U' V' where
  value x := j (E.value (e.symm x))
  polar := (E.polar.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ j.toLinearMap
  quadratic a x := by
    simpa only [map_add,map_zero,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,
      LinearEquiv.coe_coe] using congrArg j (E.quadratic (e.symm a) (e.symm x))
  balanced y := by
    let k : {x // E.value x=j.symm y} ≃ {x // j (E.value (e.symm x))=y} :=
      e.toEquiv.subtypeEquiv (fun x => by
        change E.value x=j.symm y ↔ j (E.value (e.symm (e x)))=y
        rw [e.symm_apply_apply]
        exact ⟨fun h => (congrArg j h).trans (j.apply_symm_apply y),
          fun h => (j.symm_apply_apply _).symm.trans (congrArg j.symm h)⟩)
    rw [← Nat.card_congr k,← Nat.card_congr e.toEquiv,← Nat.card_congr j.toEquiv]
    exact E.balanced (j.symm y)
  zero_fibre := by
    obtain ⟨H,mem⟩ := E.zero_fibre
    refine ⟨H.comap e.symm.toLinearMap,fun x => ?_⟩
    change j (E.value (e.symm x))=0 ↔ e.symm x ∈ H
    rw [← mem,← j.map_zero,j.injective.eq_iff]
  trivial := by
    intro a ha
    have h : e.symm a ∈ common_directions E.value := by
      intro x
      obtain ⟨b,hb,hc⟩ := ha (e x)
      refine ⟨e.symm b,?_,?_⟩
      · simpa only [LinearEquiv.symm_apply_apply] using j.injective hb
      · simpa only [map_add,LinearEquiv.symm_apply_apply] using j.injective hc
    have hz : e.symm a=0 := E.trivial h
    exact e.symm.injective (by simpa using hz)

def extend_balanced (E : BalancedModel U V) : BalancedModel (F × (V × U)) (F × V) where
  value := selector_map E.value
  polar := selector_polar E.polar
  quadratic := selector_quadratic E.value E.polar E.quadratic
  balanced := selector_uniform E.value E.balanced
  trivial := selector_common_zero E.value E.trivial
  zero_fibre := by
    obtain ⟨H,mem⟩ := E.zero_fibre
    refine ⟨(⊥ : Submodule F F).prod ((⊤ : Submodule F V).prod H),?_⟩
    rintro ⟨a,b,x⟩
    constructor
    · intro h
      have ha : a=0 := congrArg Prod.fst h
      exact ⟨ha,Submodule.mem_top,(mem x).mp (by simpa [selector_map,ha] using congrArg Prod.snd h)⟩
    · rintro ⟨ha,_,hx⟩
      change a=0 at ha
      simp [selector_map,ha,(mem x).mpr hx]

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.BalancedModel
#print axioms Green53QuadraticProfiles.transport_balanced
#print axioms Green53QuadraticProfiles.extend_balanced
