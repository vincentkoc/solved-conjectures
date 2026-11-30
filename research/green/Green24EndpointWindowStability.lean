import Green24EndpointRanks

/-! # Charging failed four-point windows to missing ordered endpoints -/

namespace Green24EndpointWindowStability

open Finset Green24AffineEndpointCount Green24TrisectionWindow Green24EndpointRanks
open scoped Classical

def Regular (A : Finset ℤ) (i : ℕ) : Prop :=
  entry A (i+1)-entry A i = entry A (i+2)-entry A (i+1) ∧
  entry A (i+2)-entry A (i+1) = entry A (i+3)-entry A (i+2)

noncomputable def bad (A : Finset ℤ) := (range (A.card-3)).filter fun i => ¬ Regular A i

def charged (A : Finset ℤ) (i : ℕ) (e : ℤ × ℤ) : Prop :=
  aligned (entry A i) (entry A (i+1)) (entry A (i+2)) (entry A (i+3)) e.1 e.2

theorem pays {A : Finset ℤ} {i : ℕ} (hi : i ∈ bad A) :
    ∃ e ∈ missing A, charged A i e := by
  obtain ⟨ir,fail⟩ := mem_filter.mp hi
  have top : i+3 < A.card := by have u := mem_range.mp ir; omega
  have ab : entry A i < entry A (i+1) := entry_lt (Nat.lt_succ_self i) (by omega : i+1 < A.card)
  have bc : entry A (i+1) < entry A (i+2) := entry_lt (Nat.lt_succ_self (i+1)) (by omega : i+2 < A.card)
  have cd : entry A (i+2) < entry A (i+3) := entry_lt (Nat.lt_succ_self (i+2)) top
  by_contra! none
  apply fail
  apply four_sites ab bc cd
  intro x hx z hz orient modulo
  have sub := window_subset top
  have ne : x ≠ z := by rcases orient with h|h; exact h.1.ne; exact h.1.ne'
  have hit : third x z ∈ A := by
    by_contra miss
    have e : (x,z) ∈ missing A := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨sub hx,sub hz⟩,ne,modulo⟩,miss⟩
    exact none (x,z) e orient
  have bounds {u : ℤ} (mem : u ∈ window A i) : entry A i ≤ u ∧ u ≤ entry A (i+3) := by
    simp only [window,sites,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨xl,xh⟩ := bounds hx
  obtain ⟨zl,zh⟩ := bounds hz
  exact window_convex top hit (by unfold third; omega) (by unfold third; omega)

theorem multiplicity {A : Finset ℤ} {e : ℤ × ℤ} (mem : e ∈ missing A) :
    ((bad A).filter fun i => charged A i e).card ≤ 2 := by
  obtain ⟨p,_⟩ := mem_filter.mp mem
  obtain ⟨pair,ne,_⟩ := mem_filter.mp p
  obtain ⟨rank,rb,eq⟩ := indexed (mem_product.mp pair).1
  have cover {i : ℕ} (hi : i ∈ (bad A).filter fun i => charged A i e) :
      if e.1 < e.2 then i=rank ∨ i=rank-1 else i=rank-2 ∨ i=rank-3 := by
    obtain ⟨ib,pay⟩ := mem_filter.mp hi
    have t := mem_range.mp (mem_filter.mp ib).1
    have same {j : ℕ} (bound : j < A.card) (hit : e.1=entry A j) : rank=j :=
      entry_injective rb bound (eq.trans hit)
    rcases pay with ⟨lt,h|h⟩|⟨gt,h|h⟩
    · rw [if_pos lt]; exact Or.inl (same (by omega) h).symm
    · rw [if_pos lt]; have := same (by omega) h; omega
    · rw [if_neg gt.not_gt]; have := same (by omega) h; omega
    · rw [if_neg gt.not_gt]; have := same (by omega) h; omega
  by_cases less : e.1 < e.2
  · have sub : ((bad A).filter fun i => charged A i e) ⊆ {rank,rank-1} := by
      intro i h
      simpa [less] using cover h
    exact (card_le_card sub).trans (by simpa using card_insert_le rank {rank-1})
  · have sub : ((bad A).filter fun i => charged A i e) ⊆ {rank-2,rank-3} := by
      intro i h
      simpa [less] using cover h
    exact (card_le_card sub).trans (by simpa using card_insert_le (rank-2) {rank-3})

/-- The number of defective four-point windows is at most twice the difference
between the residue-compatible pair count and the actual copy count. -/
theorem stability (A : Finset ℤ) : (bad A).card ≤ 2*(missing A).card := by
  classical
  calc
    _ = ∑ _i ∈ bad A, 1 := by simp
    _ ≤ ∑ i ∈ bad A, ((missing A).filter fun e => charged A i e).card := by
      apply sum_le_sum
      intro i hi
      obtain ⟨e,he,pay⟩ := pays hi
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,pay⟩⟩
    _ = ∑ e ∈ missing A, ((bad A).filter fun i => charged A i e).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ missing A, 2 := sum_le_sum fun _ he => multiplicity he
    _ = _ := by simp [mul_comm]

end Green24EndpointWindowStability

#print axioms Green24EndpointWindowStability.Regular
#print axioms Green24EndpointWindowStability.bad
#print axioms Green24EndpointWindowStability.charged
#print axioms Green24EndpointWindowStability.pays
#print axioms Green24EndpointWindowStability.multiplicity
#print axioms Green24EndpointWindowStability.stability
