import Green53ShearedFrameFamilies

/-! # Choosing one exceptional row and the pins in each ordinary row -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

def zeros {n : ℕ} (v : Cube n) := univ.filter fun j => v j=0

theorem choose_row {K n r : ℕ} (b : Fin K → Frame n) (y : Cube n)
    (clean : b∉collision_frames K (near_words n r)) :
    ∃ o : Option (Fin K), (∀ i, some i≠o → r≤(zeros (b i y)).card) ∧
      (∀ i,some i=o → (zeros (b i y)).card<r) := by
  classical
  by_cases ex : ∃ i,(zeros (b i y)).card<r
  · obtain ⟨j,hj⟩ := ex
    refine ⟨some j,?_,fun i hi => by obtain rfl := Option.some.inj hi; exact hj⟩
    intro i hi
    by_contra! h
    exact clean (mem_filter.mpr ⟨mem_univ _,i,j,(fun e => hi (congrArg some e)),y,
      mem_filter.mpr ⟨mem_univ _,h⟩,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  · exact ⟨none,fun i _ => Nat.le_of_not_gt (fun h => ex ⟨i,h⟩),by simp⟩

theorem choose_pins {K n r : ℕ} (b : Fin K → Frame n) (y : Cube n) (o : Option (Fin K))
    (normal : ∀ i,some i≠o → r≤(zeros (b i y)).card) :
    ∃ p : Fin K → Finset (Fin n), ∀ i,
      (some i=o → p i=paired_pins (b i y)) ∧
      (some i≠o → p i⊆zeros (b i y) ∧ (p i).card=r) := by
  classical
  have choices (i : Fin K) : ∃ U : Finset (Fin n),
      (some i=o → U=paired_pins (b i y)) ∧ (some i≠o → U⊆zeros (b i y) ∧ U.card=r) := by
    by_cases e : some i=o
    · exact ⟨_,fun _ => rfl,fun ne => (ne e).elim⟩
    · obtain ⟨U,hU,hc⟩ := exists_subset_card_eq (normal i e)
      exact ⟨U,fun he => (e he).elim,fun _ => ⟨hU,hc⟩⟩
  choose p hp using choices
  exact ⟨p,hp⟩

theorem pin_savings {K n r : ℕ} (b : Fin K → Frame n) (y : Cube n) (o : Option (Fin K))
    (p : Fin K → Finset (Fin n))
    (special : ∀ i,some i=o → p i=paired_pins (b i y))
    (near : ∀ i,some i=o → (zeros (b i y)).card<r)
    (normal : ∀ i,some i≠o → (p i).card=r) :
    (labelled_sites p \ core_at n o).card ≤ K*r ∧ (labelled_sites p).card ≤ n/2+K*r := by
  classical
  have row (i : Fin K) : (p i \ fixed_part n o i).card ≤ r := by
    by_cases e : some i=o
    · rw [special i e]
      simpa [fixed_part,e] using (extra_pair_pins (b i y)).trans (near i e).le
    · simp [fixed_part,e,normal i e]
  have small : (labelled_sites p \ core_at n o).card ≤ K*r := by
    rw [core_at,sites_sdiff,sites_card]
    simpa using (sum_le_sum (s:=univ) (fun i _ => row i))
  have inc : labelled_sites p ⊆ core_at n o ∪ (labelled_sites p \ core_at n o) := by
    intro z hz
    by_cases he : z∈core_at n o
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,he⟩)
  exact ⟨small,(card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add (core_at_card n o) small))⟩

end Green53PairedComplements

#print axioms Green53PairedComplements.choose_row
#print axioms Green53PairedComplements.choose_pins
#print axioms Green53PairedComplements.pin_savings
