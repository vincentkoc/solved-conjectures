import Green97QueenFibreParameters
import FormalConjectures.GreensOpenProblems.«97»

/-! Identify the three injectivity conditions with the pinned toroidal queen predicate. -/

namespace Green97ToroidalBoardCount

open Green97TranslationFibres Green97

variable (n : ℕ) [NeZero n]

def rowEquiv : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv

theorem row_val (i : Fin n) : rowEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (ZMod.natCast_zmod_val (n := n+1) i).symm

def columns (σ : Equiv.Perm (Fin n)) : ZMod n → ZMod n := ((rowEquiv n).permCongr σ)

theorem columns_at (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    columns n σ (rowEquiv n i) = ((σ i).val : ZMod n) := by
  rw [columns, Equiv.permCongr_apply, Equiv.symm_apply_apply, row_val]

theorem board_columns (σ : Equiv.Perm (Fin n)) : Board (columns n σ) ↔ IsToroidalQueens σ := by
  let e := rowEquiv n
  have hd : (fun x ↦ columns n σ x - x) ∘ e = fun i ↦ ((σ i).val : ZMod n) - (i.val : ZMod n) :=
    funext fun i ↦ congrArg₂ (· - ·) (columns_at n σ i) (row_val n i)
  have hs : (fun x ↦ columns n σ x + x) ∘ e = fun i ↦ ((σ i).val : ZMod n) + (i.val : ZMod n) :=
    funext fun i ↦ congrArg₂ (· + ·) (columns_at n σ i) (row_val n i)
  unfold Board IsToroidalQueens
  rw [← hd, ← hs, Equiv.injective_comp, Equiv.injective_comp]
  exact and_iff_right ((e.permCongr σ).injective)

noncomputable def solutionEquiv :
    {σ : Equiv.Perm (Fin n) // IsToroidalQueens σ} ≃ {f : ZMod n → ZMod n // Board f} where
  toFun s := ⟨columns n s.val, (board_columns n s.val).mpr s.property⟩
  invFun s := by
    let p := Equiv.ofBijective s.val ⟨s.property.1, Finite.surjective_of_injective s.property.1⟩
    let σ := ((rowEquiv n).permCongr).symm p
    have hc : columns n σ = s.val := by
      change ⇑((rowEquiv n).permCongr (((rowEquiv n).permCongr).symm p)) = s.val
      rw [Equiv.apply_symm_apply]; rfl
    exact ⟨σ, (board_columns n σ).mp (hc ▸ s.property)⟩
  left_inv s := by
    apply Subtype.ext
    apply Equiv.injective ((rowEquiv n).permCongr)
    rw [Equiv.apply_symm_apply]
    ext x
    rfl
  right_inv s := by
    apply Subtype.ext
    change ⇑((rowEquiv n).permCongr (((rowEquiv n).permCongr).symm _)) = s.val
    rw [Equiv.apply_symm_apply]; rfl

theorem literal_count : Nat.card {f : ZMod n → ZMod n // Board f} = numToroidalQueens n := by
  classical
  rw [← Nat.card_congr (solutionEquiv n), Nat.card_eq_fintype_card]
  unfold numToroidalQueens
  exact Fintype.card_subtype _

end Green97ToroidalBoardCount
