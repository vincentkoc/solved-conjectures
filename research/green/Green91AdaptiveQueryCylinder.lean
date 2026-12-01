import Green91FairTranscriptBudget

/-! # Conditional law of the unqueried edges of a finite fair graph -/

open Finset Green91FairTranscriptBudget

namespace Green91AdaptiveQueryCylinder

variable {E O : Type*} [DecidableEq E]

/-- Averages over the possible subsets of the remaining edge set `u`. -/
noncomputable def cube (u p : Finset E) (f : Finset E → ℝ) : ℝ :=
  (∑ s ∈ u.powerset, f (s ∪ p)) / (2 : ℝ)^u.card

theorem cube_branch (u p : Finset E) {e : E} (he : e ∉ u) (hp : e ∉ p)
    (no yes : Finset E → ℝ) :
    cube (insert e u) p (fun s => if e ∈ s then yes s else no s) =
      (cube u p no + cube u (insert e p) yes)/2 := by
  classical
  unfold cube
  rw [Finset.sum_powerset_insert he, Finset.card_insert_of_notMem he, pow_succ]
  have hn : (∑ s ∈ u.powerset, (if e ∈ s ∪ p then yes (s ∪ p) else no (s ∪ p))) =
      ∑ s ∈ u.powerset, no (s ∪ p) := by
    apply Finset.sum_congr rfl
    intro s hs
    have h := Finset.notMem_mono (Finset.mem_powerset.1 hs) he
    simp [h,hp]
  simp only [Finset.insert_union, Finset.mem_insert_self, if_true, Finset.union_insert]
  rw [hn]
  ring

/-- Deterministic execution on the completed edge set. -/
def run (s : Finset E) : Tree E O → List (E × Bool) → List (E × Bool) × O
  | .leaf o, h => (h,o)
  | .ask e no yes, h =>
    if e ∈ s then run s yes ((e,true)::h) else run s no ((e,false)::h)

/-- All queries are new along each possible transcript. -/
def fresh : Tree E O → Finset E → Prop
  | .leaf _, _ => True
  | .ask e no yes, u => e ∈ u ∧ fresh no (u.erase e) ∧ fresh yes (u.erase e)

noncomputable def leafAverage
    (f : List (E × Bool) → O → Finset E → ℝ) :
    Tree E O → Finset E → Finset E → List (E × Bool) → ℝ
  | .leaf o, u, p, h => cube u p (f h o)
  | .ask e no yes, u, p, h =>
    (leafAverage f no (u.erase e) p ((e,false)::h) +
     leafAverage f yes (u.erase e) (insert e p) ((e,true)::h))/2

theorem residual_law (T : Tree E O) (u p : Finset E) (hp : Disjoint u p)
    (ht : fresh T u) (h : List (E × Bool)) (f : List (E × Bool) → O → Finset E → ℝ) :
    cube u p (fun s => f (run s T h).1 (run s T h).2 s) = leafAverage f T u p h := by
  classical
  induction T generalizing u p h with
  | leaf o => rfl
  | ask e no yes ihn ihy =>
    obtain ⟨he, hn, hy⟩ := ht
    have hpe : e ∉ p := Finset.disjoint_left.1 hp he
    have hd : Disjoint (u.erase e) p := hp.mono_left (Finset.erase_subset e u)
    have hdi : Disjoint (u.erase e) (insert e p) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨Finset.notMem_erase e u,hd⟩
    let branch (child : Tree E O) (b : Bool) (s : Finset E) :=
      f (run s child ((e,b)::h)).1 (run s child ((e,b)::h)).2 s
    have H (s : Finset E) :
        f (run s (.ask e no yes) h).1 (run s (.ask e no yes) h).2 s =
          if e ∈ s then branch yes true s else branch no false s := by
      by_cases hq : e ∈ s <;> simp [run,branch,hq]
    simp_rw [H]
    have hs := cube_branch (u.erase e) p (e := e) (Finset.notMem_erase e u) hpe
      (branch no false) (branch yes true)
    rw [Finset.insert_erase he] at hs
    rw [hs]
    dsimp only [branch,leafAverage]
    rw [ihn _ _ hd hn, ihy _ _ hdi hy]

#print axioms cube_branch
#print axioms residual_law

end Green91AdaptiveQueryCylinder
