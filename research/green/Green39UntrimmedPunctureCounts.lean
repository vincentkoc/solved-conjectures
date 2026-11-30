import Green39TrimmedTupleBounds

/-! # Comparing every event of the raw and trimmed puncture counts -/

open Finset Green39SpacingSampleTrim Green39SpacingEdgeCoordinates Green39TrimmedTupleBounds
open scoped Classical

namespace Green39UntrimmedPunctureCounts

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem mismatch (σ : I ≃ I) (one : ∀ i, i ≠ σ i) (two : ∀ i, i ≠ σ (σ i))
    {n m t : ℕ} (inside : t < m) :
    ((samples I n).filter (fun f => keys σ m t f ≠ trim σ (keys σ m t f))).card ≤
      Fintype.card I * adjacent (Fintype.card I) n m t 1 := by
  classical
  let W := samples I n
  let R := keys σ m t
  let T := fun f => trim σ (R f)
  let missed := fun i => W.filter (fun f => i∈R f ∧ i∉T f)
  have inc (f) : T f⊆R f := filter_subset _ _
  have covers : (W.filter fun f => R f≠T f) ⊆ (univ : Finset I).biUnion missed := by
    intro f h
    obtain ⟨mem,ne⟩ := mem_filter.mp h
    obtain ⟨i,a,b⟩ := not_subset.mp (show ¬R f⊆T f from fun h => ne (Subset.antisymm h (inc f)))
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem,a,b⟩⟩
  have single (i : I) : (missed i).card ≤ adjacent (Fintype.card I) n m t 1 := by
    have apart : distant σ {i} := by
      constructor <;> intro x hx <;> obtain rfl := mem_singleton.mp hx
      · simpa using (one x).symm
      · simpa using (two x).symm
    have le := loss (n:=n) apart inside
    have eqn : (W.filter (fun f => i∈R f)).card =
        (W.filter (fun f => i∈T f)).card+(missed i).card := by
      have h := card_filter_add_card_filter_not (s:=W.filter (fun f => i∈R f)) (fun f => i∈T f)
      have cancel : (W.filter fun f => i∈R f).filter (fun f => i∈T f)=W.filter (fun f => i∈T f) := by
        ext f
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,inc f h.2⟩,h.2⟩⟩
      rw [cancel,filter_filter] at h
      exact h.symm
    simp only [rawCount,trimCount,singleton_subset_iff,card_singleton,one_mul] at le
    change (W.filter (fun f => i∈R f)).card ≤ (W.filter (fun f => i∈T f)).card+_ at le
    omega
  calc
    _ ≤ ((univ : Finset I).biUnion missed).card := card_le_card covers
    _ ≤ ∑ i, (missed i).card := card_biUnion_le
    _ ≤ ∑ _i : I, adjacent (Fintype.card I) n m t 1 := sum_le_sum fun i _ => single i
    _ = _ := by simp

theorem event_error {X Y : Type*} (W : Finset X) (f g : X → Y) (Q : Y → Prop) :
    |(((W.filter (fun x => Q (f x))).card:ℝ)-(W.filter (fun x => Q (g x))).card)| ≤
      ((W.filter (fun x => f x≠g x)).card:ℝ) := by
  classical
  have bound (a b : X → Y) :
      (W.filter fun x => Q (a x)).card ≤
        (W.filter fun x => Q (b x)).card+(W.filter (fun x => a x≠b x)).card := by
    have sub : (W.filter fun x => Q (a x)) ⊆
        (W.filter fun x => Q (b x)) ∪ (W.filter fun x => a x≠b x) := by
      intro x hx
      obtain ⟨mem,h⟩ := mem_filter.mp hx
      by_cases eqn : a x=b x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,eqn ▸ h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,eqn⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  have hi := bound f g
  have lo := bound g f
  have swap : W.filter (fun x => g x≠f x)=W.filter (fun x => f x≠g x) := by
    ext x
    simp only [mem_filter,ne_comm (a:=g x) (b:=f x)]
  rw [swap] at lo
  have up : ((W.filter (fun x => Q (f x))).card:ℝ) ≤
      (W.filter (fun x => Q (g x))).card+(W.filter (fun x => f x≠g x)).card := by exact_mod_cast hi
  have down : ((W.filter (fun x => Q (g x))).card:ℝ) ≤
      (W.filter (fun x => Q (f x))).card+(W.filter (fun x => f x≠g x)).card := by exact_mod_cast lo
  rw [abs_le]
  constructor <;> linarith

#print axioms mismatch
#print axioms event_error

end Green39UntrimmedPunctureCounts
