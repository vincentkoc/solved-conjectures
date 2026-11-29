import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # The number of ordered pairs with equal finite readouts -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset
open scoped Classical
variable {X C : Type*} [Fintype C]

noncomputable def sameCode (S : Finset X) (f : X → C) : Finset (X × X) :=
  (S ×ˢ S).filter fun uv => f uv.1=f uv.2

theorem mem_sameCode (S : Finset X) (f : X → C) (uv : X × X) :
    uv∈sameCode S f ↔ (uv.1∈S ∧ uv.2∈S) ∧ f uv.1=f uv.2 := by
  classical
  simp only [sameCode,mem_filter,mem_product]

theorem collision_mass (S : Finset X) (f : X → C) :
    S.card^2 ≤ Fintype.card C*(sameCode S f).card := by
  classical
  let A (c : C) := S.filter fun x => f x=c
  have count := card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=f) (fun x _ => mem_univ _)
  have pair (c : C) : (sameCode S f).filter (fun uv => f uv.1=c) = A c ×ˢ A c := by
    ext ⟨u,v⟩
    simp only [sameCode,A,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨h₁,h₂⟩,eq⟩,hc⟩
      exact ⟨⟨h₁,hc⟩,⟨h₂,eq.symm.trans hc⟩⟩
    · rintro ⟨⟨h₁,hc⟩,⟨h₂,hd⟩⟩
      exact ⟨⟨⟨h₁,h₂⟩,hc.trans hd.symm⟩,hc⟩
  have count₂ := card_eq_sum_card_fiberwise (s:=sameCode S f) (t:=univ) (f:=fun uv => f uv.1)
    (fun x _ => mem_univ _)
  simp only [pair,card_product,←sq] at count₂
  rw [count,count₂]
  simpa [A] using sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset C) 1 (fun c => (A c).card)
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.sameCode
#print axioms Green53AlignedGaussianWindows.mem_sameCode
#print axioms Green53AlignedGaussianWindows.collision_mass
