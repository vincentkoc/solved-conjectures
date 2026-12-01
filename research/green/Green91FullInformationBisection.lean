import Green91AdaptiveQueryLowerBound

/-! # Querying all nonloop edges recovers the literal existence event -/

open Finset SimpleGraph Green91AdaptiveQueryLowerBound Green91AdaptiveQueryCylinder
open Green91FairTranscriptBudget Green91UniformGraphCube
open scoped Classical

namespace Green91FullInformationBisection

variable {E O : Type*} [DecidableEq E]

def scan (choose : Finset E → O) : List E → Finset E → Tree E O
  | [], p => .leaf (choose p)
  | e::l, p => .ask e (scan choose l p) (scan choose l (insert e p))

theorem scan_depth (choose : Finset E → O) (l : List E) (p : Finset E) :
    depth (scan choose l p) = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons e l ih => simp [scan,depth,ih]

theorem scan_output (choose : Finset E → O) (l : List E) (p A : Finset E)
    (h : List (E × Bool)) :
    (run A (scan choose l p) h).2 = choose (p ∪ (A ∩ l.toFinset)) := by
  induction l generalizing p h with
  | nil => simp [scan,run]
  | cons e l ih =>
    by_cases he : e ∈ A
    · simp only [scan,run,if_pos he,ih,List.toFinset_cons]
      congr 1; ext x; simp;grind
    · simp only [scan,run,if_neg he,ih,List.toFinset_cons]
      congr 1; ext x; simp;grind

noncomputable def chooseCut {n : ℕ} (b : ℝ) (A : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  if h : ∃ s : Finset (Fin n), s.card=n/2 ∧ b ≤
      (Green91.numFriendly (fromEdgeSet (A : Set (Sym2 (Fin n)))) s : ℝ) then h.choose else ∅

noncomputable def allEdges (n : ℕ) (b : ℝ) : Algorithm n :=
  scan (chooseCut b) (edges n).toList ∅

theorem full_depth (n : ℕ) (b : ℝ) : depth (allEdges n b) = n.choose 2 := by
  rw [allEdges,scan_depth,Finset.length_toList,edges_card]

theorem exact_event (n : ℕ) (b : ℝ) (G : SimpleGraph (Fin n)) :
    succeeds (allEdges n b) b G ↔
      ∃ s : Finset (Fin n), s.card=n/2 ∧ b ≤ (Green91.numFriendly G s : ℝ) := by
  classical
  constructor
  · intro h;exact ⟨_,h⟩
  intro h
  have sub : G.edgeFinset ⊆ edges n := by
    intro e he
    change e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset
    rw [mem_edgeFinset,edgeSet_top]
    exact not_isDiag_of_mem_edgeFinset he
  have H : ∃ s : Finset (Fin n), s.card=n/2 ∧ b ≤
      (Green91.numFriendly (fromEdgeSet (G.edgeFinset : Set _)) s : ℝ) := by simpa using h
  have out : output (allEdges n b) G = chooseCut b G.edgeFinset := by
    unfold output allEdges
    rw [scan_output,Finset.toList_toFinset,Finset.inter_eq_left.2 sub,empty_union]
  unfold Green91AdaptiveQueryLowerBound.succeeds
  rw [out,chooseCut,dif_pos H]
  simpa using H.choose_spec

theorem full_probability (n : ℕ) (b : ℝ) :
    Green91.prob n (succeeds (allEdges n b) b) =
      Green91.prob n (fun G => ∃ s : Finset (Fin n), s.card=n/2 ∧ b ≤ (Green91.numFriendly G s : ℝ)) := by
  congr 1;funext G;exact propext (exact_event n b G)

#print axioms full_probability
end Green91FullInformationBisection
