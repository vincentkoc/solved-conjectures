import Mathlib

/-! # The two forbidden mixed equations have corresponding solutions -/

open Finset
open scoped Pointwise Classical

namespace Green36MixedEquationTransfer

variable {H : Type*} [AddCommGroup H]

theorem cross {a b c d : H} (eq : a+b=c+d) : a + -d = c + -b := by
  calc
    a + -d = (a+b)-(b+d) := by abel
    _ = (c+d)-(b+d) := by rw [eq]
    _ = c + -b := by abel

theorem disjoint_iff (X Y U V : Finset H) :
    Disjoint (X+Y) (U+V) ↔ Disjoint (X + -V) (U + -Y) := by
  have forward (X Y U V : Finset H) (h : Disjoint (X+Y) (U+V)) :
      Disjoint (X + -V) (U + -Y) := by
    apply disjoint_left.mpr
    intro t left right
    obtain ⟨x,hx,v,hv,ex⟩ := mem_add.mp left
    obtain ⟨u,hu,y,hy,eu⟩ := mem_add.mp right
    have yY : -y ∈ Y := by simpa using hy
    have vV : -v ∈ V := by simpa using hv
    have eq := cross (ex.trans eu.symm)
    exact disjoint_left.mp h (mem_add.mpr ⟨x,hx,-y,yY,rfl⟩) (mem_add.mpr ⟨u,hu,-v,vV,eq.symm⟩)
  exact ⟨forward X Y U V,fun h => by simpa using forward X (-V) U (-Y) h⟩

#print axioms cross
#print axioms disjoint_iff

end Green36MixedEquationTransfer
