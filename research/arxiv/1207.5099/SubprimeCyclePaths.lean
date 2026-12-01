import Mathlib

/-! Positive closed paths in the two-state transfer operator. The all-lower
path is kept separate so its term can be combined with the determinant. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

structure Paths (ι : Type*) where
  a : List (Finset ι)
  b : List (Finset ι)
  c : List (Finset ι)
  rest : List (Finset ι)

def paths {ι : Type*} [DecidableEq ι] : List ι → Paths ι
  | [] => ⟨[∅], [], [], []⟩
  | i :: t =>
    let u := paths t
    ⟨u.c, u.rest ++ [t.toFinset], (u.a ++ u.c).map (insert i),
      (u.b ++ u.rest).map (insert i)⟩

def closedPaths {ι : Type*} [DecidableEq ι] (s : List ι) : List (Finset ι) :=
  (paths s).a ++ (paths s).rest ++
    (if Even s.length then [] else [s.toFinset, s.toFinset])

private theorem first_column {ι : Type*} [DecidableEq ι] (s : List ι) :
    ∃ u, u ∈ (paths s).a ++ (paths s).c := by
  induction s with
  | nil => exact ⟨∅, by simp [paths]⟩
  | cons i t ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨insert i u, List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)⟩

theorem closedPaths_cover {ι : Type*} [DecidableEq ι] {s : List ι} (h : 2 ≤ s.length)
    {i : ι} (hi : i ∈ s) : ∃ u ∈ closedPaths s, i ∈ u := by
  obtain _ | ⟨x,t⟩ := s
  · simp at h
  obtain _ | ⟨y,t⟩ := t
  · simp at h
  have hfirst : insert x t.toFinset ∈ (paths (x :: y :: t)).rest := by
    apply List.mem_map.mpr
    refine ⟨t.toFinset, List.mem_append_left _ ?_, rfl⟩
    simp [paths]
  obtain ⟨v,hv⟩ := first_column t
  have hsecond : insert y v ∈ (paths (x :: y :: t)).a := by
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  by_cases e : i = y
  · exact ⟨insert y v, List.mem_append_left _ (List.mem_append_left _ hsecond), by simp [e]⟩
  · refine ⟨insert x t.toFinset, List.mem_append_left _ (List.mem_append_right _ hfirst), ?_⟩
    simpa [List.mem_cons, e] using hi

theorem closedPaths_length {ι : Type*} [DecidableEq ι] (s : List ι) :
    (closedPaths s).length ≤ 2^(s.length+1)+2 := by
  have aux (t : List ι) : (paths t).a.length + (paths t).b.length +
      (paths t).c.length + (paths t).rest.length + 1 ≤ 2^(t.length+1) := by
    induction t with
    | nil => simp [paths]
    | cons i t ih =>
      simp only [paths, List.length_append,List.length_map,List.length_cons,List.length_nil]
      rw [pow_succ 2 (t.length+1)]
      omega
  have h := aux s
  simp only [closedPaths,List.length_append]
  split <;> simp only [List.length_nil,List.length_cons] <;> omega

#print axioms Arxiv.«1207.5099».CycleHeight.closedPaths_cover
#print axioms Arxiv.«1207.5099».CycleHeight.closedPaths_length

end Arxiv.«1207.5099».CycleHeight
