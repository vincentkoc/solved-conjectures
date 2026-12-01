import Green91FairMarginAtoms
import Green91AdaptiveQueryCylinder
import Green91UniformTranscriptTail

/-! # The strict majority probability after a deterministic margin shift -/

open Finset Green91FairMarginAtoms Green91AdaptiveQueryCylinder Green91UniformTranscriptTail

namespace Green91ShiftedCoinMargins

variable {X : Type*} [DecidableEq X]

def wins (S : Finset X) (d : ℕ) : Finset (Finset X) :=
  S.powerset.filter (fun A => S.card < d+2*A.card)

theorem centre (S : Finset X) : 2*(wins S 0).card ≤ 2^S.card := by
  classical
  let L := S.powerset.filter fun A => 2*A.card < S.card
  have inj : (wins S 0).card ≤ L.card := by
    apply Finset.card_le_card_of_injOn (fun A => S \ A)
    · intro A hA
      obtain ⟨hs,ha⟩ := Finset.mem_filter.1 hA
      have h := Finset.mem_powerset.1 hs
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset,?_⟩
      rw [Finset.card_sdiff_of_subset h]
      have := Finset.card_le_card h
      omega
    · intro A hA B hB hAB
      have ha := mem_powerset.1 (mem_filter.1 hA).1
      have hb := mem_powerset.1 (mem_filter.1 hB).1
      apply Finset.ext
      intro e
      by_cases he : e ∈ S
      · have h := Finset.ext_iff.1 hAB e
        simpa [he] using not_congr h
      · simp [Finset.notMem_mono ha he,Finset.notMem_mono hb he]
  have disj : Disjoint (wins S 0) L := by
    apply Finset.disjoint_left.2
    intro A hA hB
    have h := (mem_filter.1 hA).2
    have h' := (mem_filter.1 hB).2
    omega
  have sub : wins S 0 ∪ L ⊆ S.powerset := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have union := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj,Finset.card_powerset] at union
  omega

theorem step (S : Finset X) (d : ℕ) :
    (wins S (d+1)).card ≤ (wins S d).card + S.card.choose ((S.card-d)/2) := by
  classical
  have sub : wins S (d+1) ⊆ wins S d ∪ S.powersetCard ((S.card-d)/2) := by
    intro A hA
    obtain ⟨hs,ha⟩ := Finset.mem_filter.1 hA
    by_cases h : S.card < d+2*A.card
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs,h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 hs,by omega⟩
  simpa using (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem shifted_tail (S : Finset X) (d : ℕ) :
    cube S ∅ (fun A => flag (S.card < d+2*A.card)) ≤
      1/2+d*Real.sqrt (2/(S.card+1 : ℝ)) := by
  classical
  have mass (j : ℕ) : cube S ∅ (fun A => flag (S.card < j+2*A.card)) =
      ((wins S j).card : ℝ)/2^S.card := by
    simp [cube,wins,flag,Finset.sum_boole]
  rw [mass]
  have hd : 0 < (2:ℝ)^S.card := by positivity
  induction d with
  | zero =>
    have h : 2*((wins S 0).card : ℝ) ≤ (2:ℝ)^S.card := by exact_mod_cast centre S
    simp only [Nat.cast_zero,zero_mul,add_zero]
    rw [div_le_iff₀ hd]
    linarith
  | succ d ih =>
    have H : ((wins S (d+1)).card : ℝ) ≤ (wins S d).card+S.card.choose ((S.card-d)/2) := by
      exact_mod_cast step S d
    have h := div_le_div_of_nonneg_right H hd.le
    rw [add_div] at h
    have a := atom_bound S.card ((S.card-d)/2)
    push_cast
    linarith

#print axioms shifted_tail
end Green91ShiftedCoinMargins
