import Green51ShortSyndromeColumns

/-! # Packing bounds for binary syndrome columns -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51ShortErasureBudgets

variable {b n : ℕ} (H : Fin n → Fin b → F)

theorem pair_length (good : detects H 2) : n+1≤2^b := by
  obtain ⟨non,inj⟩ := (detects_two H).mp good
  let f : Option (Fin n) → (Fin b → F) := fun i => i.elim 0 H
  have mono : Function.Injective f := by
    intro i j eq
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (non j eq.symm).elim
    | some i =>
      cases j with
      | none => exact (non i eq).elim
      | some j => exact congrArg some (inj eq)
  simpa [Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective f mono

theorem triple_length (positive : 0<n) (good : detects H 3) : 2*n≤2^b := by
  obtain ⟨two,avoid⟩ := (detects_three H).mp good
  have inj := ((detects_two H).mp two).2
  let z : Fin n := ⟨0,positive⟩
  let f : Bool × Fin n → (Fin b → F) := fun p => if p.1 then H z+H p.2 else H p.2
  have mono : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,c⟩ eq
    cases i <;> cases j <;> simp only [f,Bool.false_eq_true,if_false,if_true] at eq
    · exact Prod.ext rfl (inj eq)
    · exact (avoid z c a eq.symm).elim
    · exact (avoid z a c eq).elim
    · exact Prod.ext rfl (inj (add_left_cancel eq))
  simpa [Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective f mono

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.pair_length
#print axioms Green51ShortErasureBudgets.triple_length
