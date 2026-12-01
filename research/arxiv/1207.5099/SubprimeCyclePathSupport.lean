import SubprimeCyclePaths

/-! The closed path supports use only the positions already traversed. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

def Supported {ι : Type*} (l : List (Finset ι)) (t : Finset ι) : Prop :=
  ∀ u ∈ l, u ⊆ t

theorem paths_supported {ι : Type*} [DecidableEq ι] (t : List ι) :
    Supported (paths t).a t.toFinset ∧ Supported (paths t).b t.toFinset ∧
    Supported (paths t).c t.toFinset ∧ Supported (paths t).rest t.toFinset := by
  induction t with
  | nil => simp [paths, Supported]
  | cons i t ih =>
    obtain ⟨ha,hb,hc,hr⟩ := ih
    have bigger (l : List (Finset ι)) (h : Supported l t.toFinset) :
        Supported l (insert i t.toFinset) :=
      fun u hu => (h u hu).trans (Finset.subset_insert _ _)
    have both (u v : List (Finset ι)) (hu : Supported u t.toFinset) (hv : Supported v t.toFinset) :
        Supported ((u ++ v).map (insert i)) (insert i t.toFinset) := by
      intro a h
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp h
      apply Finset.insert_subset_insert
      exact (List.mem_append.mp hb').elim (hu b) (hv b)
    change Supported (paths t).c (i::t).toFinset ∧ _
    simp only [paths,List.toFinset_cons]
    refine ⟨bigger _ hc, ?_, both _ _ ha hc, both _ _ hb hr⟩
    apply bigger
    intro a h
    rcases List.mem_append.mp h with h | h
    · exact hr a h
    · simpa only [List.mem_singleton.mp h] using (Finset.Subset.refl t.toFinset)

#print axioms Arxiv.«1207.5099».CycleHeight.paths_supported

end Arxiv.«1207.5099».CycleHeight
