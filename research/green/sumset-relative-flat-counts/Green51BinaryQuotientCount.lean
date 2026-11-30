import Green51AffineCarrierAction
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Surjective presentations of a fixed carrier differ by a unique output automorphism -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats
open scoped Classical

abbrev OutputAut (r : ℕ) := Cube r ≃ₗ[ZMod 2] Cube r
abbrev Presentation (d r : ℕ) := {f : Hom d r // Function.Surjective f} × Cube r

noncomputable def outputCarrier {d r : ℕ} (v : Presentation d r) : Carrier d r :=
  ⟨fibre v.1.val v.2,mem_family.mpr ⟨_,v.1.property,_,rfl⟩⟩

theorem same_kernel {d r : ℕ} (v w : Presentation d r) (h : outputCarrier v=outputCarrier w) :
    v.1.val.ker=w.1.val.ker := by
  obtain ⟨p,hp⟩ := v.1.property v.2
  have relation (x : Cube d) : v.1.val x=v.2 ↔ w.1.val x=w.2 := by
    have eq := congrArg Subtype.val h
    have mem := Finset.ext_iff.mp eq x
    simpa [outputCarrier,fibre] using mem
  have hq := (relation p).mp hp
  ext x
  simpa only [LinearMap.mem_ker,map_add,hp,hq,add_eq_right] using relation (x+p)

theorem output_transport {d r : ℕ} (f g : Hom d r) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (eq : f.ker=g.ker) : ∃ u : OutputAut r,∀ x,u (f x)=g x := by
  let e := f.quotKerEquivOfSurjective hf
  let h := g.quotKerEquivOfSurjective hg
  let a := Submodule.quotEquivOfEq f.ker g.ker eq
  refine ⟨e.symm.trans (a.trans h),fun x => ?_⟩
  change h (a (e.symm (f x)))=g x
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  exact g.quotKerEquivOfSurjective_apply_mk hg x

noncomputable def post {d r : ℕ} (u : OutputAut r) (v : Presentation d r) : Presentation d r :=
  (⟨u.toLinearMap.comp v.1.val,u.surjective.comp v.1.property⟩,u v.2)

theorem same_presentation {d r : ℕ} (v w : Presentation d r) :
    outputCarrier v=outputCarrier w ↔ ∃! u : OutputAut r,post u v=w := by
  constructor
  · intro h
    obtain ⟨u,comm⟩ := output_transport _ _ v.1.property w.1.property (same_kernel v w h)
    have first : (post u v).1=w.1 := Subtype.ext (LinearMap.ext comm)
    obtain ⟨p,hp⟩ := v.1.property v.2
    have mem : p∈(outputCarrier v).val := by simp [outputCarrier,fibre,hp]
    rw [h] at mem
    have hq : w.1.val p=w.2 := (mem_filter.mp mem).2
    have second : u v.2=w.2 := hp ▸ (comm p).trans hq
    refine ⟨u,Prod.ext first second,?_⟩
    intro z hz
    apply LinearEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := v.1.property y
    exact (congrArg (fun a : Presentation d r => a.1.val x) hz).trans (comm x).symm
  · rintro ⟨u,rfl,_⟩
    apply Subtype.ext
    ext x
    change x∈fibre v.1.val v.2 ↔ x∈fibre (u.toLinearMap.comp v.1.val) (u v.2)
    simp [fibre]

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.same_kernel
#print axioms Green51AffineCountConcentration.output_transport
#print axioms Green51AffineCountConcentration.same_presentation
