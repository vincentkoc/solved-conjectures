import Green51LocalColorLoad
import Green51DyadicFibreBank

/-! # A partition with local control of shifted and unshifted fibre mass -/

open scoped Pointwise

open Finset Green51WeightedClasses
open scoped Classical BigOperators

namespace Green51SharedLines

variable {Q V C : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [DecidableEq V] [Fintype C] [Nonempty C] [DecidableEq C]

theorem colour_bank (two : ∀ x : Q, x+x=0) (D : Finset (Q × V)) (Y : Finset Q) (h : ℕ) :
    ∃ f : Q → C, ∀ j ∈ Y,
      Fintype.card C * (∑ i ∈ (Y.filter fun v => f v=f j).erase j, (h+mass D (j+i))) ≤
      Y.card*h+D.card := by
  classical
  let w (i v : Q) := if i ∈ Y ∧ v ∈ Y then h+mass D (i+v) else 0
  have sym (i v : Q) : w i v=w v i := by simp [w,and_comm,add_comm i v]
  obtain ⟨f,hf⟩ := least_load (C := C) w sym
  refine ⟨f,fun j hj => ?_⟩
  let S := Y.filter fun v => f v=f j
  have class_eq : (univ.erase j).filter (fun v => v ∈ Y ∧ f v=f j) = S.erase j := by
    ext v
    simp [S,and_assoc,and_left_comm,and_comm]
  have load_eq : load w f j (f j) = ∑ i ∈ S.erase j,(h+mass D (j+i)) := by
    rw [←class_eq,sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases a : v ∈ Y <;> by_cases b : f v=f j <;> simp [w,hj,a,b]
  have total : ∑ i : Q, w j i = Y.card*h + (D.filter fun d => j+d.1 ∈ Y).card := by
    have subset : (univ.filter fun v : Q => v ∈ Y) = Y := by ext;simp
    calc
      _ = ∑ i ∈ Y,(h+mass D (j+i)) := by
        conv_rhs => rw [←subset,sum_filter]
        apply sum_congr rfl
        intro v _
        simp only [w,hj,true_and]
      _ = _ := by rw [sum_add_distrib,shifted_mass two D Y j];simp
  have lower := hf j
  rw [load_eq] at lower
  exact lower.trans ((sum_le_sum_of_subset_of_nonneg (erase_subset j _) (fun _ _ _ => Nat.zero_le _)).trans
    (total.le.trans (Nat.add_le_add_left (card_filter_le ..) _)))

end Green51SharedLines

#print axioms Green51SharedLines.colour_bank
