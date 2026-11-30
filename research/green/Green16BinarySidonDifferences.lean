import Green16BinaryDigitCollisions
import FormalConjectures.GreensOpenProblems.«31»

/-! # Distinct nonzero differences for binary Sidon codes -/

namespace Green16BinarySidonDifferences

open Green16BinaryDigitCollisions

def Unique {n : ℕ} (C : Finset (Word n)) : Prop :=
  ∀ a∈C,∀ b∈C,∀ c∈C,∀ d∈C, diff a b≠0 → diff a b=diff c d → a=c ∧ b=d

theorem exchange {n : ℕ} (a b c d : Word n) :
    diff a b=diff c d ↔ (fun i => (b i).val+(c i).val)=(fun i => (a i).val+(d i).val) := by
  constructor
  · intro e
    funext i
    have h := congrFun e i
    unfold diff at h
    omega
  · intro e
    funext i
    have h := congrFun e i
    unfold diff
    omega

theorem canonical {n : ℕ} (C : Finset (Word n)) :
    Green31.IsBinarySidon (C : Set (Word n)) ↔ Unique C := by
  constructor
  · intro h a ha b hb c hc d hd ne eq
    rcases h hb hc ha hd ((exchange a b c d).mp eq) with ⟨ba,_⟩|⟨bd,ca⟩
    · exact False.elim (ne ((zero_iff a b).mpr ba.symm))
    · exact ⟨ca.symm,bd⟩
  · intro h a b c d ha hb hc hd eq
    have e := (exchange a c d b).mpr eq.symm
    by_cases zero : diff a c=0
    · exact Or.inl ⟨(zero_iff a c).mp zero, ((zero_iff d b).mp (e.symm.trans zero)).symm⟩
    · obtain ⟨ad,cb⟩ := h a ha c hc d hd b hb zero e
      exact Or.inr ⟨ad,cb.symm⟩

end Green16BinarySidonDifferences

#print axioms Green16BinarySidonDifferences.canonical
