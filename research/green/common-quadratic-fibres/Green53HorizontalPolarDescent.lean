import Green53PolarRadicalCover
import Green53SurjectivePolarFlat

/-! # Removing a scalar quadratic coordinate on a subspace -/

open scoped Pointwise

open Green50QuadraticGraphs
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U]
  [AddCommGroup V] [Module F V] [Fintype V]

theorem reduce_polar_coordinate (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a))
    (l : Module.Dual F V) (hl : l ≠ 0) :
    ∃ (H : Submodule F U) (g : H → l.ker) (C : H →ₗ[F] H →ₗ[F] l.ker),
      Module.finrank F U ≤ Module.finrank F H + Module.finrank F (component B l).range + 1 ∧
      (∀ a x, g x + g (x+a) = C a x + (g 0 + g a)) ∧
      (∀ x y : H, g x = g y → f x = f y) := by
  classical
  let R := (component B l).ker
  have rad (a : R) (x : U) : l (B a.val x) = 0 :=
    LinearMap.congr_fun (show component B l a.val = 0 from a.property) x
  have form (x a : U) : f (x+a) + f 0 = f x + f 0 + (B a x + (f a + f 0)) := by
    have h := congrArg (fun v => f x + v) (quad a x)
    rw [← add_assoc,ZModModule.add_self,zero_add] at h
    rw [h];abel
  let L : R →ₗ[F] F :=
    { toFun := fun x => l (f x + f 0)
      map_add' := by
        intro x a
        change l (f (x.val+a.val) + f 0) = _
        rw [form,map_add,l.map_add (B a.val x.val),rad,zero_add]
      map_smul' := by
        intro c x
        rcases (show ∀ z : F, z=0 ∨ z=1 from by decide) c with rfl | rfl <;>
          simp [ZModModule.add_self] }
  let H := L.ker.map R.subtype
  have scalar (x : H) : l (f x.val + f 0) = 0 := by
    obtain ⟨z,hz,e⟩ := x.property
    exact e ▸ (show L z=0 from hz)
  obtain ⟨v,hv⟩ := (LinearMap.surjective hl) (1 : F)
  let pr : V →ₗ[F] V := LinearMap.id - l.smulRight v
  have proj (y : V) : pr y ∈ l.ker := by
    change l (y - l y • v) = 0
    simp [hv]
  let P := pr.codRestrict l.ker proj
  let g (x : H) := P (f x.val + f 0)
  let C := (B.compl₁₂ H.subtype H.subtype).compr₂ P
  refine ⟨H,g,C,?_,?_,?_⟩
  · have rk := (component B l).finrank_range_add_finrank_ker
    have rk' := L.finrank_range_add_finrank_ker
    have le := Submodule.finrank_le L.range
    rw [Module.finrank_self] at le
    have dim : Module.finrank F H = Module.finrank F L.ker :=
      Submodule.finrank_map_subtype_eq R L.ker
    dsimp only [R] at rk' dim
    omega
  · intro a x
    change P (f x.val + f 0) + P (f (x.val+a.val) + f 0) =
      P (B a.val x.val) + (P (f 0 + f 0) + P (f a.val + f 0))
    rw [form,ZModModule.add_self,map_zero,zero_add,P.map_add (f x.val + f 0),
      ← add_assoc,ZModModule.add_self,zero_add,map_add]
  · intro x y e
    have h := congrArg Subtype.val e
    change (f x.val + f 0) - l (f x.val + f 0) • v =
      (f y.val + f 0) - l (f y.val + f 0) • v at h
    simpa only [scalar,zero_smul,sub_zero,add_left_inj] using h

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.reduce_polar_coordinate
