import Green53QuadraticTestClasses

/-! # Transport of complete colour tests under linear coordinate changes -/

open scoped Pointwise

open Green53QuadraticProfiles
namespace Green53ColourProducts

local notation "F" => ZMod 2
variable {U V U' V' I J : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [AddCommGroup U'] [Module F U'] [AddCommGroup V'] [Module F V']

theorem transport_tests (f : U → V) (e : U ≃ₗ[F] U') (j : V ≃ₗ[F] V') (Y : Set V') :
    selected_doubles (fun x => j (f (e.symm x))) Y={0} ↔ selected_doubles f (j ⁻¹' Y)={0} := by
  have equiv' (z : U') :
      z∈selected_doubles (fun x => j (f (e.symm x))) Y ↔ e.symm z∈selected_doubles f (j ⁻¹' Y) := by
    constructor
    · intro hit y hy
      obtain ⟨x,v,h⟩ := (cell_double_iff _ _ _).mp (hit (j y) hy)
      exact (cell_double_iff _ _ _).mpr ⟨e.symm x,j.injective v,
        by simpa only [map_add] using j.injective h⟩
    · intro hit y hy
      obtain ⟨v,rfl⟩ := j.surjective y
      obtain ⟨x,h,hz⟩ := (cell_double_iff _ _ _).mp (hit v hy)
      exact (cell_double_iff _ _ _).mpr ⟨e x,by simp [h],by simp [map_add,hz]⟩
  constructor
  · intro eq'
    ext x
    rw [← e.symm_apply_apply x,← equiv',eq',Set.mem_singleton_iff,Set.mem_singleton_iff]
    simp
  · intro eq'
    ext x
    rw [equiv',eq',Set.mem_singleton_iff,Set.mem_singleton_iff]
    simp

noncomputable def reindex_classes (E : ClassModel U V I)
    (e : U ≃ₗ[F] U') (j : V ≃ₗ[F] V') (t : I ≃ J) : ClassModel U' V' J where
  toBalancedModel := transport_balanced E.toBalancedModel e j
  label v := t (E.label (j.symm v))
  pairs i := by
    obtain ⟨a,b,ne,ha,hb⟩ := E.pairs (t.symm i)
    exact ⟨j a,j b,fun h => ne (j.injective h),by simp [ha],by simp [hb]⟩
  rare := by
    obtain ⟨i,a,b,ne,h⟩ := E.rare
    refine ⟨t i,j a,j b,fun eq' => ne (j.injective eq'),?_⟩
    intro y
    obtain ⟨v,rfl⟩ := j.surjective y
    simp [h]
  complete Y := by
    change selected_doubles (fun x => j (E.value (e.symm x))) Y={0} ↔ _
    rw [transport_tests,E.complete]
    constructor
    · intro h i
      obtain ⟨v,hv,hi⟩ := h (t.symm i)
      exact ⟨j v,hv,by simp [hi]⟩
    · intro h i
      obtain ⟨v,hv,hi⟩ := h (t i)
      exact ⟨j.symm v,by simpa using hv,t.injective hi⟩

end Green53ColourProducts

#print axioms Green53ColourProducts.transport_tests
#print axioms Green53ColourProducts.reindex_classes
