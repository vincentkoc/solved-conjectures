import Erdos478PrimeGapDigitObstruction
import Erdos478PrimeLengthConjugacy

/-! A single auxiliary digit certifies double transitivity of the rational
Galois action on the roots of a prime-length factorial gap. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial BinaryGap
noncomputable section

def digitWitness (q k : ℕ) : Prop :=
  k%q=1 ∧
    ((k/q:ℕ):ZMod q)≠0 ∧ 1+((k/q:ℕ):ZMod q)≠0 ∧
    ¬IsSquare (signedDigit q k ((k/q:ℕ):ZMod q))

theorem prime_digit_has_obstruction {q k : ℕ} [hp : Fact q.Prime] (large : 5≤q)
    (pk : k.Prime) (less : q<k) (w : digitWitness q k) : residueObstruction q k := by
  obtain ⟨rem,ha,hb,ns⟩ := w
  have length : k=q*(k/q)+1 := by simpa only [←rem] using (Nat.div_add_mod k q).symm
  have divpos : 0<k/q := Nat.div_pos less.le hp.out.pos
  generalize eq : k/q=t at length ha hb ns divpos
  cases t with
  | zero => omega
  | succ m =>
    have odd := pk.odd_of_ne_two (by omega)
    have qodd := hp.out.odd_of_ne_two (by omega)
    have even : Even (q-1) := by obtain ⟨n,hn⟩ := qodd; exact Nat.even_iff.mpr (by omega)
    have dpos : 0<q-1 := by omega
    have cop0 : (q-1).Coprime k := (pk.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt dpos (by omega))).symm
    have ident : (m+2)+(q-1)*(m+1)=k := by
      calc
        (m+2)+(q-1)*(m+1) = ((q-1)+1)*(m+1)+1 := by ring
        _ = k := by rw [Nat.sub_add_cancel hp.out.pos]; exact length.symm
    have cop : (q-1).Coprime (m+2) :=
      (Nat.coprime_add_mul_left_right _ _ (m+1)).mp (ident.symm ▸ cop0)
    apply digit_residue_obstruction length odd even cop
    · simpa only [Nat.cast_succ] using ha
    · convert hb using 1; push_cast; ring
    · simpa only [Nat.cast_succ] using ns

theorem digit_gap_pair_conjugacy {q k : ℕ} [Fact q.Prime] (large : 5≤q)
    (pk : k.Prime) (less : q<k) (w : digitWitness q k)
    {a b c d : (rationalGap k).rootSet (rationalGap k).SplittingField}
    (hab : a≠b) (hcd : c≠d) :
    ∃ σ : (rationalGap k).SplittingField ≃ₐ[ℚ] (rationalGap k).SplittingField,
      σ (a:_)=(c:_) ∧ σ (b:_)=(d:_) :=
  gap_pair_conjugacy_of_obstruction pk less.le (prime_digit_has_obstruction large pk less w) hab hcd

#print axioms digitWitness
#print axioms prime_digit_has_obstruction
#print axioms digit_gap_pair_conjugacy
end
end Erdos478.PrimeLengthSieve
