import Erdos478BinaryResiduePeriods
import Erdos478PrimeLengthConjugacy
import Erdos478RootlessPrimeGaps

/-! Combine the six ternary discriminant classes, the earlier binary
cubic classes, and eight additional binary quartic and quintic classes. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial BinaryGap
noncomputable section

def binaryExtra (l : ℕ) : Prop :=
  l % 15 = 2 ∨ l % 15 = 13 ∨ l % 31 = 4 ∨ l % 31 = 5 ∨
  l % 31 = 8 ∨ l % 31 = 23 ∨ l % 31 = 26 ∨ l % 31 = 27

def localClasses (l : ℕ) : Prop := ternaryClass l ∨ broad l ∨ binaryExtra l

theorem extra_binary_obstruction {l : ℕ} (hl : l.Prime) (large : 5 < l)
    (extra : binaryExtra l) : residueObstruction 2 l := by
  have odd := hl.eq_two_or_odd.resolve_left (by omega)
  have length : l = 2 * (l / 2) + 1 := by omega
  have cop (d : ℕ) (hd : 0 < d) (lt : d < l) : d.Coprime l :=
    (hl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd lt)).symm
  unfold binaryExtra at extra
  rcases extra with h | h | h | h | h | h | h | h
  · exact binary_residue_obstruction binary_certificate_4_8 (by decide) length
      (by change l / 2 % 15 = 8; omega) (cop 4 (by decide) (by omega))
  · exact binary_residue_obstruction binary_certificate_4_6 (by decide) length
      (by change l / 2 % 15 = 6; omega) (cop 4 (by decide) (by omega))
  · exact binary_residue_obstruction binary_certificate_5_17 (by decide) length
      (by change l / 2 % 31 = 17; omega) (cop 5 (by decide) (by omega))
  · exact binary_residue_obstruction binary_certificate_5_2 (by decide) length
      (by change l / 2 % 31 = 2; omega) (cop 5 (by decide) (by omega))
  · exact binary_residue_obstruction binary_certificate_5_19 (by decide) length
      (by change l / 2 % 31 = 19; omega) (cop 5 (by decide) (by omega))
  · exact binary_residue_obstruction binary_certificate_5_11 (by decide) length
      (by change l / 2 % 31 = 11; omega) (cop 5 (by decide) (by omega))
  · exact binary_residue_obstruction binary_certificate_5_28 (by decide) length
      (by change l / 2 % 31 = 28; omega) (cop 5 (by decide) (by omega))
  · exact binary_residue_obstruction binary_certificate_5_13 (by decide) length
      (by change l / 2 % 31 = 13; omega) (cop 5 (by decide) (by omega))

theorem local_class_pair_conjugacy {l : ℕ} (hl : l.Prime) (large : 5 < l) (chosen : localClasses l)
    {a b c d : (rationalGap l).rootSet (rationalGap l).SplittingField}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : (rationalGap l).SplittingField ≃ₐ[ℚ] (rationalGap l).SplittingField,
      σ (a : _) = (c : _) ∧ σ (b : _) = (d : _) := by
  rcases chosen with ternary | cubic | extra
  · exact ternary_gap_pair_conjugacy hl ternary hab hcd
  · exact broad_root_pair_conjugate hl cubic (by omega) hab hcd
  · exact gap_pair_conjugacy_of_obstruction hl (by omega : 2 ≤ l)
      (extra_binary_obstruction hl large extra) hab hcd

#print axioms binaryExtra
#print axioms localClasses
#print axioms extra_binary_obstruction
#print axioms local_class_pair_conjugacy
end
end Erdos478.PrimeLengthSieve
