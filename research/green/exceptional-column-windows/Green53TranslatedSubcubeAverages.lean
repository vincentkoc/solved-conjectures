import Green53MaskedWalshRows

/-! # Transferring lower counts on translated slices to the full cube -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset
open scoped Classical
variable {G Y : Type*} [AddCommGroup G] [Fintype G] [Fintype Y] [Nonempty Y]

theorem translation_double_count (v:Y → G) (P:G → Prop) [DecidablePred P] :
    ∑ x:G,(univ.filter (fun y:Y => P (x+v y))).card =
    Fintype.card Y*(univ.filter P).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _y:Y,∑ x:G,if P x then 1 else 0 := by
      apply sum_congr rfl
      intro y _
      exact Equiv.sum_comp (Equiv.addRight (v y)) (fun x:G => if P x then 1 else 0)
    _ = _ := by simp [nsmul_eq_mul]

theorem min_slice_le_global (v:G → G) (P:G → Prop) [DecidablePred P] (m:ℕ)
    (all : ∀ x:G,m≤(univ.filter (fun y:G => P (x+v y))).card) :
    m≤(univ.filter P).card := by
  classical
  have h := sum_le_sum (s:=(univ:Finset G)) (fun x _ => all x)
  rw [translation_double_count] at h
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.translation_double_count
#print axioms Green53ExceptionalColumns.min_slice_le_global
