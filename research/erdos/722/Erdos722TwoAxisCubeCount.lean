import Erdos722PairDirectionNormalForm
import Erdos722FourSymbolSquares

/-! # A Latin square parametrizes cubes fixed by two basis shifts on the last two axes -/
namespace Erdos722.FourSymbolTranslations
open LatinFillings
open scoped Classical
noncomputable section

def axisPair (t : S) : Word := ![0,0,t,t]

private theorem shift_iff (q : Quasigroup) (t : S) : ShiftFixed (axisPair t) q ↔
    ∀ x y z, q.val x y (z ^^^ t)=q.val x y z ^^^ t := by
  rw [fixed_table_iff]
  simp [axisPair]

private theorem row_formula (f : S → S)
    (one : ∀ z, f (z ^^^ 1)=f z ^^^ 1) (two : ∀ z, f (z ^^^ 2)=f z ^^^ 2) :
    ∀ z, f z=f 0 ^^^ z := by
  intro z
  fin_cases z
  · exact (Fin.xor_zero _).symm
  · exact one 0
  · exact two 0
  · change f ((1:S) ^^^ 2)=_
    rw [two,show f 1=f 0 ^^^ 1 from one 0]
    exact (by decide +kernel : ∀ x : S, (x ^^^ 1) ^^^ 2=x ^^^ 3) _

private def expand (s : FourSymbolSquares.Square) : Quasigroup :=
  ⟨fun x y z => s.val x y ^^^ z,
    fun y z => (xorPerm z).injective.comp (s.prop.2 y),
    fun x z => (xorPerm z).injective.comp (s.prop.1 x),
    fun x y => by
      intro i j h
      apply (xorPerm (s.val x y)).injective
      change i ^^^ s.val x y=j ^^^ s.val x y
      simpa only [Fin.xor_comm] using h⟩

private theorem expanded_fixed (s : FourSymbolSquares.Square) (t : S) :
    ShiftFixed (axisPair t) (expand s) := by
  apply (shift_iff _ _).mpr
  intro x y z
  exact (by decide +kernel : ∀ a b c : S, a ^^^ (b ^^^ c)=(a ^^^ b) ^^^ c) _ _ _

/-- At fixed inactive coordinates, the remaining permutation is a translation.
Its offset is a Latin square in the inactive coordinates. -/
def basis_pair_equiv : jointFixed (axisPair 2) (axisPair 1) ≃ FourSymbolSquares.Square where
  toFun q := ⟨fun x y => q.val.val x y 0,fun x => q.val.prop.2.1 x 0,fun y => q.val.prop.1 y 0⟩
  invFun s := ⟨expand s,expanded_fixed s 2,expanded_fixed s 1⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext x y z
    exact (row_formula (q.val.val x y) ((shift_iff _ _).mp q.prop.2 x y)
      ((shift_iff _ _).mp q.prop.1 x y) z).symm
  right_inv s := by
    apply Subtype.ext
    funext x y
    exact Fin.xor_zero _

theorem basis_pair_count : Nat.card (jointFixed (axisPair 2) (axisPair 1))=576 := by
  rw [Nat.card_congr basis_pair_equiv,FourSymbolSquares.square_count]

#print axioms axisPair
#print axioms basis_pair_equiv
#print axioms basis_pair_count
end
end Erdos722.FourSymbolTranslations
