import Green51BirthdaySumsetDimension

/-! # Growing an affine cube along a new direction -/

open scoped Pointwise

open Finset
namespace Green51SidonThinning
open scoped Classical

theorem heavy_outside {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T B : Finset G) (pos : T.Nonempty) (big : 2*B.card≤T.card) :
    ∃ x∉B,T.card^2 ≤ 2*Fintype.card G*(T.filter fun z => z+x∈T).card := by
  classical
  let f (x : G) := (T.filter fun z => z+x∈T).card
  have row (z : G) : (∑ x : G, if z+x∈T then 1 else 0)=T.card := by
    calc
      _ = ∑ x : G,if x∈T then 1 else 0 := Equiv.sum_comp (Equiv.addLeft z) (fun x => if x∈T then (1:ℕ) else 0)
      _ = _ := by simp
  have total : (∑ x,f x)=T.card^2 := by unfold f;simp_rw [card_filter];rw [sum_comm];simp [row,pow_two]
  have card := T.card_le_univ
  have nz := card_pos.mpr pos
  have ne : Bᶜ.Nonempty := card_pos.mp (by rw [card_compl];omega)
  obtain ⟨x,hx,best⟩ := exists_max_image Bᶜ f ne
  have inside : (∑ y∈B,f y)≤B.card*T.card := by simpa using sum_le_sum (s:=B) (fun y _ => show f y≤T.card from card_filter_le ..)
  have outside : (∑ y∈Bᶜ,f y)≤Fintype.card G*f x := by
    have small := sum_le_sum (s:=Bᶜ) best
    simp only [sum_const,smul_eq_mul] at small
    exact small.trans (Nat.mul_le_mul_right _ (card_le_univ Bᶜ))
  have split := B.sum_add_sum_compl f
  rw [total] at split
  refine ⟨x,mem_compl.mp hx,?_⟩
  change T.card^2≤2*Fintype.card G*f x
  nlinarith only [split,inside,outside,Nat.mul_le_mul_right T.card big]

end Green51SidonThinning

#print axioms Green51SidonThinning.heavy_outside
