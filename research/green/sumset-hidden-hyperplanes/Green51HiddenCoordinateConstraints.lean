import Green51MissingPointIntersections

/-! # Linear forms parametrizing all hyperplanes avoiding a marked point -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles Green51FixedCodimensionFlats Green51FlatMultiplicityLaw
open scoped Classical
abbrev Normal (d : ℕ) := Cube d →ₗ[ZMod 2] Cube 1

noncomputable def normalSpace {d : ℕ} (D : Finset (Cube d)) (w : Cube d) : Submodule (ZMod 2) (Normal d) where
  carrier := {f | ∀ x∈D,f (x-w)=0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg x hx; simp [hf x hx,hg x hx]
  smul_mem' := by intro a f hf x hx; simp [hf x hx]

noncomputable def tag {d : ℕ} (w : Cube d) (f : Normal d) := univ.filter (fun x => f (x-w)≠0)

theorem bit_onto {d : ℕ} {f : Normal d} (hf : f≠0) : Function.Surjective f := by
  obtain ⟨a,ha⟩ : ∃ a,f a≠0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  intro b
  by_cases z : b=0
  · exact ⟨0,(map_zero _).trans z.symm⟩
  · exact ⟨a,binary_value ha z⟩

theorem tag_injective {d : ℕ} (w : Cube d) : Function.Injective (tag w) := by
  intro f g eqn
  apply LinearMap.ext
  intro a
  have e : f a≠0 ↔ g a≠0 := by
    have h := Finset.ext_iff.mp eqn (a+w)
    simpa [tag] using h
  by_cases z : f a=0
  · have gz : g a=0 := by by_contra b;exact (e.mpr b) z
    exact z.trans gz.symm
  · exact binary_value z (e.mp z)

theorem tag_fibre {d : ℕ} (w : Cube d) (f : Normal d) {v : Cube 1} (hv : v≠f w) :
    tag w f=Green51FixedCodimensionFlats.fibre f v := by
  ext x
  simp only [tag,Green51FixedCodimensionFlats.fibre,mem_filter,mem_univ,true_and,map_sub,sub_ne_zero]
  exact ⟨fun h => binary_value h hv,fun e => e ▸ hv⟩

theorem normal_iff {d : ℕ} {D : Finset (Cube d)} {w : Cube d} (hw : w∈D) (S : Finset (Cube d)) :
    S∈flatFamily d 1 ∧ Disjoint D S ↔ ∃ f∈normalSpace D w,f≠0 ∧ tag w f=S := by
  constructor
  · rintro ⟨mem,avoid⟩
    obtain ⟨f,hf,v,eqn⟩ := mem_family.mp mem
    have nw : w∉S := fun h => Finset.disjoint_left.mp avoid hw h
    have hv : v≠f w := fun h => nw (eqn ▸ mem_filter.mpr ⟨mem_univ _,h.symm⟩)
    have eq : tag w f=S := (tag_fibre w f hv).trans eqn
    have nz : f≠0 := by rintro rfl;exact hv (by obtain ⟨a,ha⟩ := hf v;exact ha.symm)
    refine ⟨f,?_,nz,eq⟩
    intro a ha
    by_contra out
    exact Finset.disjoint_left.mp avoid ha (eq ▸ (mem_filter.mpr ⟨mem_univ _,out⟩ : a∈tag w f))
  · rintro ⟨f,hf,nz,rfl⟩
    let one : Cube 1 := fun _ => 1
    have ne : one≠0 := fun z => (one_ne_zero : (1:ZMod 2)≠0) (congrFun z 0)
    have diff : f w+one≠f w := fun eq => ne (add_eq_left.mp eq)
    refine ⟨mem_family.mpr ⟨f,bit_onto nz,f w+one,(tag_fibre w f diff).symm⟩,?_⟩
    exact Finset.disjoint_left.mpr fun a ha h => (mem_filter.mp h).2 (hf a ha)

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.bit_onto
#print axioms Green51HiddenFlatSampling.tag_injective
#print axioms Green51HiddenFlatSampling.tag_fibre
#print axioms Green51HiddenFlatSampling.normal_iff
