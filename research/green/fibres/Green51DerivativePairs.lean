import Green51DerivativeCharacters

/-! # The paired preimages at the counting threshold -/

namespace Green51FibreBalance
open Finset
open scoped Classical
variable {W G : Type*} [AddCommGroup W] [AddCommGroup G] [Module F W] [Module F G] [Fintype W] [Fintype G] [DecidableEq G]
theorem fibre_min_two (f : W → G) (h : W) (nh : h ≠ 0) (onto : ∀ v, ∃ x, f x+f (x+h) = v) (z : G) :
    2 ≤ (univ.filter fun x => f x+f (x+h) = z).card := by
  classical
  obtain ⟨x, e⟩ := onto z
  have ne : x ≠ x+h := fun ee => nh (add_left_cancel ((add_zero x).trans ee)).symm
  exact one_lt_card.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, e⟩, x+h, mem_filter.mpr ⟨mem_univ _, by
    simpa only [add_assoc, ZModModule.add_self, add_zero, add_comm (f (x+h))] using e⟩, ne⟩

theorem cardinal_room (f : W → G) (h : W) (nh : h ≠ 0) (onto : ∀ v, ∃ x, f x+f (x+h) = v) :
    2*Fintype.card G ≤ Fintype.card W := by
  classical
  have total := card_eq_sum_card_fiberwise (f := fun x : W => f x+f (x+h)) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  have lower := sum_le_sum (s := (univ : Finset G)) (fun z _ => fibre_min_two f h nh onto z)
  rw [← total] at lower
  simpa [mul_comm] using lower

theorem paired_derivative (f : W → G) (h : W) (nh : h ≠ 0)
    (onto : ∀ v, ∃ x, f x+f (x+h) = v) (tight : Fintype.card W = 2*Fintype.card G) (v : G) :
    (univ.filter fun x => f x+f (x+h) = v).card = 2 := by
  classical
  let U (z : G) := univ.filter fun x => f x+f (x+h) = z
  have lo (z : G) : 2 ≤ (U z).card := fibre_min_two f h nh onto z
  have total := card_eq_sum_card_fiberwise (f := fun x : W => f x+f (x+h)) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  have eq : ∑ z, (U z).card = 2*Fintype.card G := by
    simpa only [U, card_univ, tight] using total.symm
  change (U v).card = 2
  by_contra bad
  have gt : (∑ _z : G, (2 : ℕ))<∑ z, (U z).card := sum_lt_sum (fun i _ => lo i)
    ⟨v, mem_univ _, lt_of_le_of_ne (lo v) (Ne.symm bad)⟩
  simp [eq, mul_comm] at gt
end Green51FibreBalance

#print axioms Green51FibreBalance.fibre_min_two
#print axioms Green51FibreBalance.cardinal_room
#print axioms Green51FibreBalance.paired_derivative
