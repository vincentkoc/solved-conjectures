import Green24TrisectionWindow

/-! # Consecutive elements of a finite integer set -/

namespace Green24EndpointRanks

open Finset Green24TrisectionWindow

noncomputable def entry (A : Finset ℤ) (i : ℕ) : ℤ :=
  if hi : i < A.card then A.orderEmbOfFin rfl ⟨i,hi⟩ else 0

theorem entry_mem {A : Finset ℤ} {i : ℕ} (hi : i < A.card) : entry A i ∈ A := by
  simp [entry,hi]

theorem entry_lt {A : Finset ℤ} {i j : ℕ} (ij : i < j) (bound : j < A.card) :
    entry A i < entry A j := by
  rw [entry,dif_pos (ij.trans bound),entry,dif_pos bound]
  exact (A.orderEmbOfFin rfl).strictMono ij

theorem entry_injective {A : Finset ℤ} {i j : ℕ} (ib : i < A.card) (jb : j < A.card)
    (eq : entry A i = entry A j) : i = j := by
  rcases lt_trichotomy i j with lt|same|gt
  · exact ((entry_lt lt jb).ne eq).elim
  · exact same
  · exact ((entry_lt gt ib).ne eq.symm).elim

theorem indexed {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) :
    ∃ i : ℕ, i < A.card ∧ entry A i=x := by
  let j := (A.orderIsoOfFin rfl).symm ⟨x,hx⟩
  refine ⟨j,j.isLt,?_⟩
  rw [entry,dif_pos j.isLt]
  exact congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply ⟨x,hx⟩)

noncomputable def window (A : Finset ℤ) (i : ℕ) : Finset ℤ :=
  sites (entry A i) (entry A (i+1)) (entry A (i+2)) (entry A (i+3))

theorem window_subset {A : Finset ℤ} {i : ℕ} (bound : i+3 < A.card) : window A i ⊆ A := by
  intro x hx
  simp only [window,sites,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> apply entry_mem <;> omega

theorem window_convex {A : Finset ℤ} {i : ℕ} (bound : i+3 < A.card)
    {x : ℤ} (hx : x ∈ A) (low : entry A i ≤ x) (high : x ≤ entry A (i+3)) : x ∈ window A i := by
  obtain ⟨j,jb,rfl⟩ := indexed hx
  have ij : i ≤ j := by
    by_contra! bad
    exact (entry_lt bad (by omega : i < A.card)).not_ge low
  have ji : j ≤ i+3 := by
    by_contra! bad
    exact (entry_lt bad jb).not_ge high
  have cases : j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> simp [window,sites]

end Green24EndpointRanks

#print axioms Green24EndpointRanks.entry
#print axioms Green24EndpointRanks.entry_mem
#print axioms Green24EndpointRanks.entry_lt
#print axioms Green24EndpointRanks.entry_injective
#print axioms Green24EndpointRanks.indexed
#print axioms Green24EndpointRanks.window
#print axioms Green24EndpointRanks.window_subset
#print axioms Green24EndpointRanks.window_convex
