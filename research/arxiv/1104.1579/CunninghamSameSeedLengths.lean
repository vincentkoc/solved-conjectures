import CunninghamSameSeedPatterns

/-! Simultaneous exact lengths of the two canonical Cunningham chains. -/
namespace CunninghamChain.SameSeedPatterns
open Finset

private def prefixes (k l : ℕ) : Finset Site :=
  ((range k).image (fun i => (true,i))) ∪ ((range l).image (fun i => (false,i)))

private def stops (k l : ℕ) : Finset Site := {(true,k),(false,l)}

private theorem prefix_true (k l i : ℕ) : (true,i)∈prefixes k l ↔ i<k := by
  simp [prefixes]

private theorem prefix_false (k l i : ℕ) : (false,i)∈prefixes k l ↔ i<l := by
  simp [prefixes]

private theorem separation (k l : ℕ) : Disjoint (prefixes k l) (stops k l) := by
  rw [disjoint_left]
  intro w hw hit
  simp only [stops,mem_insert,mem_singleton] at hit
  rcases hit with rfl | rfl
  · exact (lt_irrefl _ (prefix_true .. |>.mp hw))
  · exact (lt_irrefl _ (prefix_false .. |>.mp hw))

private theorem canonical {p k l : ℕ} (hk : 0<k) (hl : 0<l) :
    Realizes p (prefixes k l) (stops k l) ↔
      IsFirstKindChainOfLength p k ∧ IsSecondKindChainOfLength p l := by
  constructor
  · rintro ⟨good,bad⟩
    exact ⟨⟨hk,fun i hi => good (true,i) ((prefix_true ..).mpr hi),
      bad (true,k) (by simp [stops])⟩,⟨hl,fun i hi => good (false,i) ((prefix_false ..).mpr hi),
      bad (false,l) (by simp [stops])⟩⟩
  · rintro ⟨⟨_,hp,hs⟩,⟨_,hq,ht⟩⟩
    constructor
    · rintro ⟨b,i⟩ h
      cases b
      · exact hq i ((prefix_false ..).mp h)
      · exact hp i ((prefix_true ..).mp h)
    · intro w h
      simp only [stops,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact hs
      · exact ht

/-- Under Dickson, prescribed positive exact lengths at one prime seed occur
infinitely often precisely when at least one chain has length one. -/
theorem exact_lengths_iff (hD : type_of% @PrimeTuplesConjecture.prime_tuples_conjecture)
    {k l : ℕ} (hk : 0<k) (hl : 0<l) :
    {p : ℕ | IsFirstKindChainOfLength p k ∧ IsSecondKindChainOfLength p l}.Infinite ↔ k=1 ∨ l=1 := by
  rw [show {p : ℕ | IsFirstKindChainOfLength p k ∧ IsSecondKindChainOfLength p l} =
    {p : ℕ | Realizes p (prefixes k l) (stops k l)} by ext p;exact (canonical hk hl).symm]
  rw [exact_patterns_iff hD _ _ (separation k l) ((prefix_true ..).mpr hk) ((prefix_false ..).mpr hl)]
  have ev (a : ℕ) (pos : 0<a) : (∀ i, i<a → Even i) ↔ a=1 := by
    constructor
    · intro h
      by_contra neq
      exact (by decide : ¬Even 1) (h 1 (by omega))
    · rintro rfl i hi
      have : i=0 := by omega
      simp [this]
  simp only [EvenSide,prefix_true,prefix_false,ev k hk,ev l hl]

private theorem unique_stop {P : ℕ→Prop} {k l : ℕ} (first : ∀ i<k,P i) (endk : ¬P k)
    (second : ∀ i<l,P i) (endl : ¬P l) : k=l := by
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim (endk (second k h))
  · exact h
  · exact False.elim (endl (first l h))

private theorem small_chains :
    (IsFirstKindChainOfLength 2 5 ∧ IsSecondKindChainOfLength 2 3) ∧
    (IsFirstKindChainOfLength 3 2 ∧ IsSecondKindChainOfLength 3 2) := by
  refine ⟨⟨two_starts_firstKind_length_five,⟨by decide,?_,?_⟩⟩,
    ⟨⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩⟩⟩
  all_goals first | (intro i hi;interval_cases i <;> norm_num [firstKindTerm,secondKindTerm]) |
    norm_num [firstKindTerm,secondKindTerm]

/-- At simultaneous lengths at least two, the exceptional seeds and both
termination indices are completely determined without Dickson. -/
theorem simultaneous_nontrivial {p k l : ℕ} (hk : 2≤k) (hl : 2≤l) :
    IsFirstKindChainOfLength p k ∧ IsSecondKindChainOfLength p l ↔
      (p=2 ∧ k=5 ∧ l=3) ∨ (p=3 ∧ k=2 ∧ l=2) := by
  constructor
  · rintro h
    have prime : p.Prime := h.1.2.1 0 (by omega)
    have small : p≤3 := by
      by_contra! big
      have ⟨good,_⟩ := (canonical (by omega : 0<k) (by omega : 0<l)).mpr h
      rcases parity_necessary big prime _ good with even | even
      · exact (by decide : ¬Even 1) (even 1 ((prefix_true ..).mpr (by omega)))
      · exact (by decide : ¬Even 1) (even 1 ((prefix_false ..).mpr (by omega)))
    have low := prime.two_le
    rcases (show p=2 ∨ p=3 by omega) with rfl | rfl
    · obtain ⟨a,b⟩ := small_chains.1
      exact Or.inl ⟨rfl,unique_stop h.1.2.1 h.1.2.2 a.2.1 a.2.2,
        unique_stop h.2.2.1 h.2.2.2 b.2.1 b.2.2⟩
    · obtain ⟨a,b⟩ := small_chains.2
      exact Or.inr ⟨rfl,unique_stop h.1.2.1 h.1.2.2 a.2.1 a.2.2,
        unique_stop h.2.2.1 h.2.2.2 b.2.1 b.2.2⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact small_chains.1
    · exact small_chains.2

#print axioms simultaneous_nontrivial

#print axioms exact_lengths_iff
end CunninghamChain.SameSeedPatterns
