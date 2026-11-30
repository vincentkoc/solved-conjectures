import SingmasterExceptionalGaps

/-! Long intervals with the complete original multiplicity profile. -/
namespace Singmaster.MultiplicityGaps

open Finset

def hasBaseline (t : ℕ) : Prop := (Singmaster.solutions t).ncard = baseline t

open scoped Classical in
theorem last_clean_gap {A B : ℕ} (hA : 6≤A)
    (space : A+((Ico A B).filter gapDefect).card < B) :
    ∃ n, A≤n ∧ n<B ∧ B≤n+1+((Ico A B).filter gapDefect).card ∧
      (∀ t, n.choose 3<t → t<(n+1).choose 3 → hasBaseline t) ∧
      ¬ hasBaseline (n.choose 3) ∧ ¬ hasBaseline ((n+1).choose 3) := by
  classical
  let s := (Ico A B).filter gapDefect
  have h : ∃ n ∈ Ico (B-(s.card+1)) B, ¬ gapDefect n := by
    by_contra! fail
    have sub : Ico (B-(s.card+1)) B ⊆ s := by
      intro n hn
      have b := mem_Ico.mp hn
      have room : A+s.card<B := space
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,b.2⟩,fail n hn⟩
    have bad := card_le_card sub
    rw [Nat.card_Ico] at bad
    have room : A+s.card<B := space
    omega
  obtain ⟨n,hn,clean⟩ := h
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have room : A+s.card<B := space
  have left : A≤n := by omega
  refine ⟨n,left,hi,?_,?_,tetrahedral_defect (by omega),tetrahedral_defect (by omega)⟩
  · change B≤n+1+s.card
    omega
  · intro t a b
    by_contra fail
    exact clean ⟨t,a,b,fail⟩

#print axioms Singmaster.MultiplicityGaps.last_clean_gap

end Singmaster.MultiplicityGaps
