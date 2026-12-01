import Green97ToroidalBoardCount
import Green97CyclicTranslationCriterion

/-! The exact number of toroidal queens boards fixed by a specified translation. -/

namespace Green97TranslationFixedCount

open Green97 Green97TranslationFibres Green97ToroidalBoardCount Green97CyclicFibreChart
open Green97CyclicTranslationCriterion

noncomputable section

open scoped Classical

def restrictedCount (n : ℕ) [NeZero n] (P : (ZMod n → ZMod n) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    IsToroidalQueens σ ∧ P (columns n σ)).card

theorem restrictedCount_eq (n : ℕ) [NeZero n] (P : (ZMod n → ZMod n) → Prop) :
    restrictedCount n P = Nat.card {f : ZMod n → ZMod n // Board f ∧ P f} := by
  classical
  let e := (Equiv.subtypeSubtypeEquivSubtypeInter (IsToroidalQueens (n := n))
    (fun σ ↦ P (columns n σ))).symm.trans <|
    ((solutionEquiv n).subtypeEquiv (p := fun s ↦ P (columns n s.val))
      (q := fun s ↦ P s.val) (fun _ ↦ Iff.rfl)).trans <|
      Equiv.subtypeSubtypeEquivSubtypeInter Board P
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

variable (d m : ℕ) [NeZero d] [NeZero m]

/-- Labelled boards invariant under the translation `(d, d*k)` in modulus `d*m`. -/
def fixedCount (k : ZMod m) : ℕ := restrictedCount (d*m) (fun f ↦ Shift d m f k)

theorem fixedCount_formula (k : ZMod m) : fixedCount d m k =
    if GoodSlope m k then numToroidalQueens d * m^d else 0 := by
  classical
  rw [fixedCount, restrictedCount_eq]
  let e := Equiv.subtypeEquivRight (fun f : ZMod (d*m) → ZMod (d*m) ↦
    and_congr_right (fun _ : Board f ↦ shift_iff d m f k))
  rw [Nat.card_congr e]
  split_ifs with hk
  · rw [Nat.card_congr ((chart d m).boardEquiv _ ((slope_board m k).mpr hk)),
      Nat.card_prod, literal_count, Nat.card_fun]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  · have : IsEmpty {f : ZMod (d*m) → ZMod (d*m) //
        Board f ∧ (chart d m).Respects (AddMonoidHom.mulLeft k) f} :=
      ⟨fun f ↦ hk ((slope_board m k).mp (((chart d m).board_iff _ f.property.2).mp f.property.1).2)⟩
    exact Nat.card_of_isEmpty

end
end Green97TranslationFixedCount
