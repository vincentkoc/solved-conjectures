import Green53UnpairedShiftSites

/-! # Counting the special and ordinary coordinates outside the common parity pins -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem cap_pins {K n r : ℕ} (b : Fin K → Frame n) (y : Cube n) (o : Option (Fin K))
    (normal : ∀ i,some i≠o → r≤(zeros (b i y)).card) :
    ∃ p : Fin K → Finset (Fin n), ∀ i,
      (some i=o → p i=baseline n ∪ remainder_sites (b i y)) ∧
      (some i≠o → p i⊆zeros (b i y) ∧ (p i).card=r) := by
  classical
  obtain ⟨old,h⟩ := choose_pins b y o normal
  refine ⟨fun i => if some i=o then baseline n ∪ remainder_sites (b i y) else old i,?_⟩
  exact fun i => ⟨fun e => if_pos e,fun ne => by simpa [ne] using (h i).2 ne⟩

theorem cap_pair_budget {K n r : ℕ} (b : Fin K → Frame n) (y : Cube n) (o : Option (Fin K))
    (p : Fin K → Finset (Fin n))
    (special : ∀ i,some i=o → p i=baseline n ∪ remainder_sites (b i y))
    (near : ∀ i,some i=o → (zeros (b i y)).card<r)
    (normal : ∀ i,some i≠o → (p i).card=r) :
    (labelled_sites p \ core_at n o).card ≤ K*(2*r) ∧ (labelled_sites p).card ≤ n/2+K*(2*r) := by
  classical
  have row (i : Fin K) : (p i \ fixed_part n o i).card ≤ 2*r := by
    by_cases e : some i=o
    · rw [special i e]
      have inc : (baseline n ∪ remainder_sites (b i y)) \ fixed_part n o i ⊆ remainder_sites (b i y) := by
        intro j hj
        refine (mem_union.mp (mem_sdiff.mp hj).1).resolve_left ?_
        simpa [fixed_part,e] using (mem_sdiff.mp hj).2
      have h := (card_le_card inc).trans (remainder_budget (b i y))
      have z := near i e
      omega
    · simpa [fixed_part,e,normal i e] using (show r≤2*r by omega)
  have small : (labelled_sites p \ core_at n o).card ≤ K*(2*r) := by
    rw [core_at,sites_sdiff,sites_card]
    simpa using (sum_le_sum (s:=univ) (fun i _ => row i))
  have inc : labelled_sites p ⊆ core_at n o ∪ (labelled_sites p \ core_at n o) := by
    intro z hz
    by_cases he : z∈core_at n o
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,he⟩)
  exact ⟨small,(card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add (core_at_card n o) small))⟩

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.cap_pins
#print axioms Green53ExactMedianCaps.cap_pair_budget
