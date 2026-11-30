import Green39PackedOffsetShadows
import Green39LightOffsetIncidence
import Green39SparseWindowMass

/-! # Local holes obstruct an unrestricted low-budget translate cover -/

open Finset Green39PackedOffsetShadows Green39LightOffsetIncidence Green39SparseWindowMass
open scoped Classical Pointwise

namespace Green39ThinExpansionHoles

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Sampled centres inside the lens of a test block. -/
def centres (A W : Finset G) (y : G) : Finset G := A ∩ lens y W

theorem incidence (A T D : Finset G) (y : G) (cover : shift y D ⊆ A+T) :
    shift y D ⊆ (centres A (T-D) y).biUnion (fun a => shift a (T ∩ shift (y-a) D)) := by
  intro x hx
  obtain ⟨u,hu,yu⟩ := mem_image.mp hx
  obtain ⟨a,ha,t,ht,atx⟩ := mem_add.mp (cover hx)
  change y+u=x at yu
  have rt : (y-a)+u=t := by
    calc
      _ = (y+u)-a := by abel
      _ = (a+t)-a := by rw [yu,atx]
      _ = _ := by abel
  have off : y-a∈T-D := mem_sub.mpr ⟨t,ht,u,hu,(eq_sub_of_add_eq rt).symm⟩
  exact mem_biUnion.mpr ⟨a,mem_inter.mpr ⟨ha,lens_iff.mpr off⟩,
    mem_image.mpr ⟨t,mem_inter.mpr ⟨ht,mem_image.mpr ⟨u,hu,rt⟩⟩,atx⟩⟩

/-- When all relevant centres avoid the common shadow, more than r of them are needed. -/
theorem missing (A T D C : Finset G) (y : G) {r : ℕ} (rp : 0<r) (wp : 0<D.card)
    (light : ∀ i : G, i∉shadow C D → r*(T∩shift i D).card < D.card)
    (cover : shift y D ⊆ A+T) :
    ¬sparse (lens y ((T-D) \ shadow C D)) r (centres A (T-D) y) := by
  rintro ⟨free,few⟩
  apply uncovered (centres A (T-D) y) (shift y D)
    (fun a => shift a (T ∩ shift (y-a) D)) rp (by simpa only [size_shift] using wp)
    few _ (incidence A T D y cover)
  intro a ha
  have outside := (mem_sdiff.mp (lens_iff.mp (free ha))).2
  simpa only [size_shift] using light (y-a) outside

theorem all_windows [Fintype G] (A T D : Finset G) {r : ℕ} (rp : 0<r) (wp : 0<D.card)
    (cover : A+T=univ) :
    ∃ C : Finset G, C.card*D.card ≤ r*T.card ∧
      ∀ y : G, ¬sparse (lens y ((T-D) \ shadow C D)) r (centres A (T-D) y) := by
  obtain ⟨C,q,light⟩ := descriptor D T r wp
  exact ⟨C,q,fun y => missing A T D C y rp wp light (cover ▸ subset_univ _)⟩

#print axioms incidence
#print axioms missing
#print axioms all_windows

end Green39ThinExpansionHoles
