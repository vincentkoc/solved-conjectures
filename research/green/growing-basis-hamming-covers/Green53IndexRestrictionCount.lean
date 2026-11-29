import Green53ProductTrialCounts

/-! # Uniform restriction to an ordered selection of distinct coordinates -/

open scoped Pointwise

open Finset
namespace Green53GrowingBasisCovers
open scoped Classical

noncomputable def restriction_equiv {I J X : Type*} (f : I ↪ J) :
    (J → X) ≃ (I → X) × ({j : J // j∉Set.range f} → X) :=
  (Equiv.piEquivPiSubtypeProd (fun j => j∈Set.range f) (fun _ => X)).trans
    (Equiv.prodCongr ((Equiv.ofInjective f f.injective).symm.arrowCongr (Equiv.refl _)) (Equiv.refl _))

theorem restriction_trials {I J X : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype X] [DecidableEq X]
    (f : I ↪ J) (A : Finset (I → X)) (d : ℕ) (bound : A.card*d≤Fintype.card (I → X)) :
    (univ.filter fun b : J → X => (fun i => b (f i))∈A).card*d≤Fintype.card (J → X) := by
  classical
  let e := restriction_equiv (X:=X) f
  let Y := {j : J // j∉Set.range f} → X
  have inject : (univ.filter fun b : J → X => (fun i => b (f i))∈A).card ≤
      (A ×ˢ (univ : Finset Y)).card := by
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro b hb
    exact mem_product.mpr ⟨(mem_filter.mp hb).2,mem_univ _⟩
  have total := Fintype.card_congr e
  rw [Fintype.card_prod] at total
  rw [card_product,card_univ] at inject
  calc
    _ ≤ A.card*d*Fintype.card Y := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right d inject
    _ ≤ Fintype.card (I → X)*Fintype.card Y := Nat.mul_le_mul_right _ bound
    _ = _ := total.symm

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.restriction_equiv
#print axioms Green53GrowingBasisCovers.restriction_trials
