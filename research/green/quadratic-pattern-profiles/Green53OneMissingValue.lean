import Green53OddImageFactor

/-! # Quadratic maps omitting one value and depending on every input dimension -/

open scoped Pointwise

open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V U' V' : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup U'] [Module F U'] [AddCommGroup V'] [Module F V']

structure OneMissing (U V : Type*) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] where
  value : U → V
  polar : U →ₗ[F] U →ₗ[F] V
  quadratic : ∀ a x, value x + value (x+a) = polar a x + (value 0 + value a)
  missing : V
  image : ∀ v, (∃ x, value x=v) ↔ v≠missing
  no_period : ∀ a, (∀ x, value (x+a)=value x) → a=0

def reindex (E : OneMissing U V) (e : U ≃ₗ[F] U') (j : V ≃ₗ[F] V') : OneMissing U' V' where
  value x := j (E.value (e.symm x))
  polar := (E.polar.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ j.toLinearMap
  quadratic a x := by
    simpa only [map_add,map_zero,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply,
      LinearEquiv.coe_coe] using congrArg j (E.quadratic (e.symm a) (e.symm x))
  missing := j E.missing
  image v := by
    constructor
    · rintro ⟨x,rfl⟩ h
      exact (E.image _).mp ⟨e.symm x,rfl⟩ (j.injective h)
    · intro hv
      have ne : j.symm v ≠ E.missing := by
        intro h;exact hv ((j.apply_symm_apply v).symm.trans (congrArg j h))
      obtain ⟨x,hx⟩ := (E.image _).mpr ne
      exact ⟨e x,by simp [hx]⟩
  no_period a h := by
    have ha := E.no_period (e.symm a) (fun x => by
      have p := j.injective (h (e x))
      simpa only [map_add,LinearEquiv.symm_apply_apply] using p)
    exact e.symm.injective (by simpa using ha)

theorem factor_dimension [Fintype U] [Fintype U'] (E : OneMissing U V)
    (L : U →ₗ[F] U') (g : U' → V) (factor : E.value = g ∘ L) :
    Module.finrank F U ≤ Module.finrank F U' := by
  have ker : L.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    exact E.no_period a (fun x => by rw [factor];simp [show L a=0 from ha])
  have rk := L.finrank_range_add_finrank_ker
  rw [ker,finrank_bot,add_zero] at rk
  exact rk ▸ Submodule.finrank_le L.range

def selector_map (f : U → V) (x : F × (V × U)) : F × V := (x.1, f x.2.2 + x.1 • x.2.1)

theorem selector_image (E : OneMissing U V) (v : F × V) :
    (∃ x, selector_map E.value x=v) ↔ v≠(0,E.missing) := by
  constructor
  · rintro ⟨⟨a,b,x⟩,rfl⟩ e
    have ha : a=0 := congrArg Prod.fst e
    have h := congrArg Prod.snd e
    exact (E.image _).mp ⟨x,rfl⟩ (by simpa [selector_map,ha] using h)
  · intro hv
    rcases v with ⟨a,y⟩
    rcases (show ∀ c : F, c=0 ∨ c=1 from by decide) a with rfl | rfl
    · have ne : y≠E.missing := fun h => hv (Prod.ext rfl h)
      obtain ⟨x,hx⟩ := (E.image _).mpr ne
      exact ⟨(0,0,x),by simp [selector_map,hx]⟩
    · exact ⟨(1,y-E.value 0,0),by simp [selector_map]⟩

theorem selector_periods (E : OneMissing U V) (p : F × (V × U))
    (period : ∀ x, selector_map E.value (x+p)=selector_map E.value x) : p=0 := by
  rcases p with ⟨a,b,h⟩
  have ha : a=0 := by simpa [selector_map] using congrArg Prod.fst (period 0)
  subst a
  have hh : h=0 := E.no_period h (fun x => by
    simpa [selector_map] using congrArg Prod.snd (period (0,0,x)))
  subst h
  have hb : b=0 := by simpa [selector_map] using congrArg Prod.snd (period (1,0,0))
  simp [hb]

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.OneMissing
#print axioms Green53QuadraticProfiles.reindex
#print axioms Green53QuadraticProfiles.factor_dimension
#print axioms Green53QuadraticProfiles.selector_map
#print axioms Green53QuadraticProfiles.selector_image
#print axioms Green53QuadraticProfiles.selector_periods
