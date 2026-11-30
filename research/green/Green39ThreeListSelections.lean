import Green39ThinGridCoordinates
import Green39ShortSelections

/-! # Three short sets hitting a family of two-variable maps

The first two sets form a grid with bounded fibres. Its image under each map
then occupies enough of the third set to be hit by one further short list.
-/

open Finset Green39ThinGridCoordinates Green39ShortSelections
open scoped Classical

namespace Green39ThreeListSelections

private theorem grid_count {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (U : Finset X) (V : Finset Y) (Q : Y → X → Prop) [∀ y,DecidablePred (Q y)] :
    ((V ×ˢ U).filter fun v => Q v.1 v.2).card = ∑ y∈V,(U.filter (Q y)).card := by
  classical
  simp only [card_filter,sum_product]

theorem select {X Y Z I : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (J : Finset I) (f : I → X → Y → Z) {s H M r v : ℕ}
    (xs : s ≤ Fintype.card X) (ys : s ≤ Fintype.card Y) (ht : H ≤ s)
    (row : ∀ i∈J,∀ x z,((univ : Finset Y).filter fun y => f i x y=z).card ≤ M)
    (col : ∀ i∈J,∀ z y,((univ : Finset X).filter fun x => f i x y=z).card ≤ M)
    (leftCost : ((J.card*Fintype.card Z*Fintype.card Y:ℕ):ℝ)*M.choose H*
      ((s:ℝ)/Fintype.card X)^H<1)
    (rightCost : ((J.card*Fintype.card Z:ℕ):ℝ)*(s*M).choose H*
      ((s:ℝ)/Fintype.card Y)^H<1)
    (rich : r*(H*H)<s*s)
    (lastCost : J.card*(Fintype.card Z-r)^v < (Fintype.card Z)^v) :
    ∃ (U : Finset X) (V : Finset Y) (W : Finset Z),U.card=s ∧ V.card=s ∧ W.card≤v ∧
      ∀ i∈J,∃ x∈U,∃ y∈V,f i x y∈W := by
  classical
  let I' := J ×ˢ (univ : Finset Z)
  let C := fun (j : I×Z) (x : X) => (univ : Finset Y).filter fun y => f j.1 x y=j.2
  have c (j : I×Z) (hj : j∈I') (y : Y) :
      ((univ : Finset X).filter fun x => y∈C j x).card≤M := by
    simpa [C] using col j.1 (mem_product.mp hj).1 j.2 y
  obtain ⟨U,V,us,vs,per⟩ := grid I' C xs ys ht
    (fun j hj x => row j.1 (mem_product.mp hj).1 x j.2) c
    (by simpa [I'] using leftCost) (by simpa [I'] using rightCost)
  let L := fun i => (V ×ˢ U).image fun e => f i e.2 e.1
  have many (i : I) (hi : i∈J) : r ≤ (L i).card := by
    have bound : (V ×ˢ U).card ≤ (L i).card*(H*H) := by
      rw [Nat.mul_comm (L i).card]
      apply card_le_mul_card_image_of_maps_to (f:=fun e : Y×X => f i e.2 e.1)
        (fun e he => mem_image_of_mem _ he)
      intro z _
      rw [grid_count U V (fun y x => f i x y=z)]
      simpa [C] using per (i,z) (mem_product.mpr ⟨hi,mem_univ z⟩)
    rw [card_product,us,vs] at bound
    by_contra! bad
    exact (not_lt_of_ge bound) ((Nat.mul_le_mul_right _ bad.le).trans_lt rich)
  have sumCost : ∑ i∈J,(L i)ᶜ.card^v < (univ : Finset Z).card^v := by
    apply lt_of_le_of_lt (sum_le_sum fun i hi => Nat.pow_le_pow_left
      (show (L i)ᶜ.card≤Fintype.card Z-r by rw [card_compl];exact Nat.sub_le_sub_left (many i hi) _) v) ?_
    simpa using lastCost
  obtain ⟨W,_,ws,hit⟩ := escape univ J (fun i => (L i)ᶜ) v sumCost
  refine ⟨U,V,W,us,vs,ws,fun i hi => ?_⟩
  obtain ⟨z,hz,good⟩ := hit i hi
  obtain ⟨⟨y,x⟩,hv,rfl⟩ := mem_image.mp (show z∈L i by simpa using good)
  exact ⟨x,(mem_product.mp hv).2,y,(mem_product.mp hv).1,hz⟩

#print axioms select

end Green39ThreeListSelections
