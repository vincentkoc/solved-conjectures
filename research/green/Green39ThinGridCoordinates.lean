import Green39SparseCatalogueIntersections

/-! # Simultaneous thinning of many sparse fibres on two axes -/

open Finset Green39SparseCatalogueIntersections Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical

namespace Green39ThinGridCoordinates

theorem thin {X I : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (J : Finset I) (C : I → Finset X) {s H M : ℕ} (hs : s ≤ Fintype.card X)
    (ht : H ≤ s) (cap : ∀ i∈J,(C i).card ≤ M)
    (cost : (J.card:ℝ)*M.choose H*((s:ℝ)/Fintype.card X)^H < 1) :
    ∃ U : Finset X,U.card=s ∧ ∀ i∈J,(U∩C i).card<H := by
  classical
  let bad := fun U : Finset X => ∃ i∈J,H ≤ (U∩C i).card
  have tail : chance bad s < 1 := (Green39SparseCatalogueIntersections.catalogue J C hs ht Fintype.card_pos cap).trans_lt cost
  by_contra! no
  have eq : good bad s = (univ : Finset X).powersetCard s := by
    ext U
    simp only [mem_good,mem_powersetCard,subset_univ,true_and]
    exact ⟨And.left,fun eq => ⟨eq,no U eq⟩⟩
  have nz : (Fintype.card X).choose s ≠ 0 := (Nat.choose_pos hs).ne'
  simp [chance,eq,nz] at tail

theorem grid {X Y I : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y] (J : Finset I) (C : I → X → Finset Y)
    {s H M : ℕ} (xs : s ≤ Fintype.card X) (ys : s ≤ Fintype.card Y) (hs : H ≤ s)
    (row : ∀ i∈J,∀ x,(C i x).card ≤ M)
    (col : ∀ i∈J,∀ y,((univ : Finset X).filter fun x => y∈C i x).card ≤ M)
    (leftCost : ((J.card*Fintype.card Y:ℕ):ℝ)*M.choose H*((s:ℝ)/Fintype.card X)^H<1)
    (rightCost : (J.card:ℝ)*(s*M).choose H*((s:ℝ)/Fintype.card Y)^H<1) :
    ∃ (U : Finset X) (V : Finset Y),U.card=s ∧ V.card=s ∧
      ∀ i∈J,∑ y∈V,(U.filter fun x => y∈C i x).card ≤ H*H := by
  classical
  let L := J ×ˢ (univ : Finset Y)
  let B := fun j : I×Y => (univ : Finset X).filter fun x => j.2∈C j.1 x
  obtain ⟨U,us,good⟩ := thin L B xs hs
    (fun j hj => col j.1 (mem_product.mp hj).1 j.2) (by simpa [L] using leftCost)
  let D := fun i => U.biUnion (C i)
  have bound (i : I) (hi : i∈J) : (D i).card ≤ s*M := by
    calc
      _  ≤  ∑ x∈U,(C i x).card := card_biUnion_le
      _  ≤  ∑ _x∈U,M := sum_le_sum fun x _ => row i hi x
      _ = _ := by simp [us]
  obtain ⟨V,vs,hits⟩ := thin J D ys hs bound rightCost
  refine ⟨U,V,us,vs,fun i hi => ?_⟩
  have per (y : Y) : (U.filter fun x => y∈C i x).card ≤ H := by
    have h := good (i,y) (mem_product.mpr ⟨hi,mem_univ y⟩)
    have eq : U∩B (i,y) = U.filter fun x => y∈C i x := by ext;simp [B]
    rw [eq] at h
    exact h.le
  calc
    _ = ∑ y∈V∩D i,(U.filter fun x => y∈C i x).card := by
      symm
      apply sum_subset inter_subset_left
      intro y hy no
      have out : y∉D i := fun h => no (mem_inter.mpr ⟨hy,h⟩)
      have empty : (U.filter fun x => y∈C i x)=∅ := filter_eq_empty_iff.mpr
        (fun x hx member => out (mem_biUnion.mpr ⟨x,hx,member⟩))
      simp [empty]
    _  ≤  ∑ _y∈V∩D i,H := sum_le_sum fun y _ => per y
    _ = (V∩D i).card*H := by simp
    _  ≤  _ := Nat.mul_le_mul_right _ (hits i hi).le

#print axioms thin
#print axioms grid

end Green39ThinGridCoordinates
