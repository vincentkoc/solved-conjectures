import Green53BinaryColumnCone

/-! # Projection of linear and affine subspaces of the binary column cone -/

open scoped Pointwise

open AffineSubspace
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I V : Type*} [AddCommGroup V] [Module F V]

theorem two_values_add (a b v : V) (h : a=0 ∨ a=v) (g : b=0 ∨ b=v) :
    a+b=0 ∨ a+b=v := by
  rcases h with rfl|rfl <;> rcases g with e|e <;> simp [e,ZModModule.add_self]

theorem vertical_choices (S : AffineSubspace F (V × (I → V)))
    (inside : (S : Set _) ⊆ column_cone I V) (z : V × (I → V)) (hz : z∈S.direction)
    (v0 : z.1=0) (p : V × (I → V)) (hp : p∈S) (i : I) : z.2 i=0 ∨ z.2 i=p.1 := by
  have h := inside (vadd_mem_of_mem_direction hz hp) i
  change z.2 i + p.2 i=0 ∨ z.2 i + p.2 i=z.1+p.1 at h
  rw [v0,zero_add] at h
  simpa only [add_assoc,ZModModule.add_self,add_zero] using
    two_values_add _ _ _ h (inside hp i)

theorem vertical_vanish (S : AffineSubspace F (V × (I → V)))
    (inside : (S : Set _) ⊆ column_cone I V) (p q : V × (I → V))
    (hp : p∈S) (hq : q∈S) (ne : p.1≠q.1) (z : V × (I → V)) (hz : z∈S.direction)
    (v0 : z.1=0) : z=0 := by
  apply Prod.ext v0
  funext i
  rcases vertical_choices S inside z hz v0 p hp i with h|a
  · exact h
  rcases vertical_choices S inside z hz v0 q hq i with h|b
  · exact h
  · exact (ne (a.symm.trans b)).elim

theorem linear_cone_bound [Finite I] [Finite V] (H : Submodule F (V × (I → V)))
    (inside : (H : Set _) ⊆ column_cone I V) : Module.finrank F H ≤ Module.finrank F V := by
  let L := (LinearMap.fst F V (I → V)).comp H.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f:=L)
  apply (LinearMap.ker_eq_bot).mp
  apply eq_bot_iff.mpr
  intro x hx
  change x.val.1=0 at hx
  apply Subtype.ext
  apply Prod.ext hx
  funext i
  exact (inside x.property i).elim id (fun eq' => eq'.trans hx)

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.two_values_add
#print axioms Green53ErasedGeometry.vertical_choices
#print axioms Green53ErasedGeometry.vertical_vanish
#print axioms Green53ErasedGeometry.linear_cone_bound
