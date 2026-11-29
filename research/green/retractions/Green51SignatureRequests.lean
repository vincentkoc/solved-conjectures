import Green51SignaturePacking

/-! # Matching individual signature requests -/

namespace Green51SignaturePacking

open Finset
open scoped Classical

/-- Assign individual requests to the three supply pools, with each pool used within its capacity. -/
theorem requests {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (α : ι → K) (β : κ → K)
    (bound : ∀ s t : Fin 3, s ≠ t →
      (univ.filter (fun i => α i = tag s)).card + (univ.filter (fun i => α i = tag t)).card ≤
      (univ.filter (fun j => β j = tag s)).card + (univ.filter (fun j => β j = tag t)).card) :
    ∃ slots : Fin 3 → Finset ι,
      (∀ i, (∑ t, if i ∈ slots t then tag t else 0) = α i) ∧
      (∀ t, (slots t).card ≤ (univ.filter (fun j => β j = tag t)).card) := by
  classical
  let fibre (t : Fin 3) := univ.filter (fun i => α i = tag t)
  obtain ⟨split, small, cap⟩ := schedule (fun t => (fibre t).card)
    (fun t => (univ.filter (fun j => β j = tag t)).card) bound
  choose R sub count using fun t => Finset.exists_subset_card_eq (small t)
  let slots (t : Fin 3) := (fibre t \ R t) ∪ (univ.erase t).biUnion R
  refine ⟨slots, ?_, ?_⟩
  · intro i
    have rt (u : Fin 3) (h : i ∈ R u) : α i = tag u := (mem_filter.mp (sub u h)).2
    have inj : Function.Injective tag := by decide
    have all : ∀ v : K, v = 0 ∨ ∃ s, v = tag s := by decide
    rcases all (α i) with hz | ⟨s,hs⟩
    · have nz : ∀ u, (0:K) ≠ tag u := by decide
      have nr (u : Fin 3) : i ∉ R u := fun h => nz u (hz.symm.trans (rt u h))
      simp [slots, fibre, hz, nz, nr]
    · have typ (u : Fin 3) (h : i ∈ R u) : s = u := inj (hs.symm.trans (rt u h))
      have memf (t : Fin 3) : i ∈ fibre t ↔ s = t := by simp [fibre,hs,inj.eq_iff]
      have member (t : Fin 3) :
          i ∈ slots t ↔ (s = t ∧ i ∉ R s) ∨ (s ≠ t ∧ i ∈ R s) := by
        simp only [slots,mem_union,mem_sdiff,memf,mem_biUnion,mem_erase,mem_univ,and_true]
        constructor
        · rintro (⟨rfl,hn⟩ | ⟨u,hu,hi⟩)
          · exact Or.inl ⟨rfl,hn⟩
          · have hsu := typ u hi
            subst u
            exact Or.inr ⟨hu,hi⟩
        · rintro (⟨rfl,hn⟩ | ⟨hne,hi⟩)
          · exact Or.inl ⟨rfl,hn⟩
          · exact Or.inr ⟨s,hne,hi⟩
      simp_rw [member,hs]
      by_cases pick : i ∈ R s
      · simp only [pick,not_true_eq_false,and_false,false_or,and_true]
        fin_cases s <;> decide
      · simp [pick]
  · intro t
    calc
      _ ≤ (fibre t \ R t).card + ((univ.erase t).biUnion R).card := card_union_le _ _
      _ ≤ (fibre t).card - split t + ∑ s ∈ univ.erase t, split s := by
        rw [card_sdiff_of_subset (sub t),count]
        exact Nat.add_le_add_left (by simpa only [count] using (show ((univ.erase t).biUnion R).card ≤ ∑ s ∈ univ.erase t, (R s).card from card_biUnion_le)) _
      _ ≤ _ := cap t

end Green51SignaturePacking

#print axioms Green51SignaturePacking.requests
