import Green53AffineSetLabels

/-! # Pair sums of a majority of quotient labels -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

noncomputable def column_labels {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (g : Frame n) :=
  univ.image fun j => Q (column g j)

theorem majority_pair {W : Type*} [Fintype W] [AddCommGroup W] (A : Finset W)
    (heavy : Fintype.card W<2*A.card) (w : W) : ∃ x∈A, ∃ y∈A,x+y=w := by
  classical
  let B := A.image (fun a => w-a)
  have size : B.card=A.card := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  by_contra! no
  have sep : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact no _ hx y hy (sub_add_cancel ..)
  have large := (A ∪ B).card_le_univ
  rw [card_union_of_disjoint sep,size] at large
  omega

theorem column_pair {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (g : Frame n)
    (many : 2^d<2*(column_labels Q g).card) (w : Cube d) :
    ∃ j k,Q (column g j)+Q (column g k)=w := by
  obtain ⟨x,hx,y,hy,eqn⟩ := majority_pair (column_labels Q g)
    (by simpa [Fintype.card_pi,ZMod.card] using many) w
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  obtain ⟨k,_,rfl⟩ := mem_image.mp hy
  exact ⟨j,k,eqn⟩

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.column_labels
#print axioms Green53ThreeZeroHammingWindow.majority_pair
#print axioms Green53ThreeZeroHammingWindow.column_pair
