import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic

/-! # Projection and full fibres of an ordinary sumset -/

open scoped Pointwise

open Finset
open scoped Pointwise

namespace Green51PeriodicRoots

variable {Q H : Type*} [AddCommGroup Q] [AddCommGroup H] [Fintype Q] [Fintype H]
  [DecidableEq Q] [DecidableEq H]

def lift (B : Finset Q) : Finset (Q × H) := B ×ˢ univ

def proj (A : Finset (Q × H)) : Finset Q := A.image Prod.fst

theorem lift_mem {B : Finset Q} {w : Q × H} : w ∈ lift B ↔ w.1 ∈ B := by simp [lift]

theorem lift_card (B : Finset Q) : (lift (H := H) B).card = B.card * Fintype.card H := by simp [lift]

theorem proj_lift (B : Finset Q) : proj (lift (H := H) B) = B := by
  ext x
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact lift_mem.mp hu
  · intro hx
    exact mem_image.mpr ⟨(x,0),lift_mem.mpr hx,rfl⟩

theorem subset_lift (A : Finset (Q × H)) : A ⊆ lift (proj A) :=
  fun x hx => lift_mem.mpr (mem_image_of_mem Prod.fst hx)

theorem projection_double (A : Finset (Q × H)) : proj (A+A) = proj A + proj A := by
  ext y
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hw
    exact add_mem_add (mem_image_of_mem Prod.fst ha) (mem_image_of_mem Prod.fst hb)
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a+b,add_mem_add ha hb,rfl⟩

theorem lift_double (B : Finset Q) : (lift (H := H) B) + lift B = lift (B+B) := by
  ext ⟨x,h⟩
  constructor
  · intro hit
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
    exact lift_mem.mpr (mem_add.mpr ⟨a.1,lift_mem.mp ha,b.1,lift_mem.mp hb,congrArg Prod.fst eq⟩)
  · intro hit
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (lift_mem.mp hit)
    exact mem_add.mpr ⟨(a,h),lift_mem.mpr ha,(b,0),lift_mem.mpr hb,Prod.ext eq (add_zero _)⟩

end Green51PeriodicRoots

#print axioms Green51PeriodicRoots.lift_mem
#print axioms Green51PeriodicRoots.lift_card
#print axioms Green51PeriodicRoots.proj_lift
#print axioms Green51PeriodicRoots.subset_lift
#print axioms Green51PeriodicRoots.projection_double
#print axioms Green51PeriodicRoots.lift_double
