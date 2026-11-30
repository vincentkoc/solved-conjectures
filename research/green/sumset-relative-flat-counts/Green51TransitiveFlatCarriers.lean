import Green51AffineCarrierAction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Transitivity on all affine carriers of a fixed codimension -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Green53BasisHoles Green51FlatMultiplicityLaw Module
open scoped Classical

theorem linear_transport {d : ℕ} (W V : Submodule (ZMod 2) (Cube d))
    (rank : finrank (ZMod 2) W=finrank (ZMod 2) V) :
    ∃ h : Cube d ≃ₗ[ZMod 2] Cube d,∀ x,x∈W ↔ h x∈V := by
  let e := LinearEquiv.ofFinrankEq W V rank
  obtain ⟨h,same⟩ := Submodule.exists_linearEquiv_restrict_eq e
  refine ⟨h,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
  · rw [←same ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).2
  · obtain ⟨w,hw⟩ := e.surjective ⟨h x,hx⟩
    have v : (w:Cube d)=x := h.injective ((same w).symm.trans (congrArg Subtype.val hw))
    exact v ▸ w.2

noncomputable def rebase {d : ℕ} (h : Cube d ≃ₗ[ZMod 2] Cube d) (p q : Cube d) : Motion d :=
  ((AffineEquiv.constVAdd (ZMod 2) (Cube d) (-p)).trans h.toAffineEquiv).trans
    (AffineEquiv.constVAdd (ZMod 2) (Cube d) q)

theorem rebase_apply {d : ℕ} (h : Cube d ≃ₗ[ZMod 2] Cube d) (p q x : Cube d) :
    rebase h p q x=q+h (x-p) := by
  change q+h (-p+x)=_
  rw [add_comm (-p),sub_eq_add_neg]

theorem carriers_transitive {d r : ℕ} (s t : Carrier d r) : ∃ g : Motion d,g • s=t := by
  obtain ⟨W,⟨p,hp⟩,rw',sw⟩ := (geometric_iff s.1).mp s.2
  obtain ⟨V,⟨q,hq⟩,rv,tv⟩ := (geometric_iff t.1).mp t.2
  obtain ⟨h,hmem⟩ := linear_transport W.direction V.direction (Nat.add_right_cancel (rw'.trans rv.symm))
  let g := rebase h p q
  have membership (x : Cube d) : x∈s.1 ↔ g x∈t.1 := by
    change x∈(s.1:Set (Cube d)) ↔ g x∈(t.1:Set (Cube d))
    rw [sw,tv]
    have wx := AffineSubspace.vsub_right_mem_direction_iff_mem hp x
    have vy := AffineSubspace.vsub_right_mem_direction_iff_mem hq (g x)
    change x-p∈W.direction ↔ x∈W at wx
    change g x-q∈V.direction ↔ g x∈V at vy
    have eq : g x-q=h (x-p) := by rw [show g x=q+h (x-p) from rebase_apply ..];abel
    rw [eq] at vy
    exact wx.symm.trans ((hmem (x-p)).trans vy)
  refine ⟨g,Subtype.ext ?_⟩
  rw [carrier_smul]
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (membership x).mp hx
  · intro hy
    exact mem_map.mpr ⟨g.symm y,(membership _).mpr (by simpa using hy),g.apply_symm_apply _⟩

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.linear_transport
#print axioms Green51AffineCountConcentration.rebase_apply
#print axioms Green51AffineCountConcentration.carriers_transitive
