import CurlingBoundedWindows

/-! Evolution of the canonical iteration while its curling numbers are determined by a suffix. -/
namespace Arxiv.«0912.2382».CurlingWindows

noncomputable def value (L : List ℤ) (n : ℕ) : ℤ := k (S L n)

noncomputable def segment (L : List ℤ) (n : ℕ) : ℕ → List ℤ
  | 0 => []
  | j+1 => segment L n j ++ [value L (n+j)]

theorem segment_length (L : List ℤ) (n j : ℕ) : (segment L n j).length=j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [segment,ih]

theorem iterate_segment (L : List ℤ) (n j : ℕ) : S L (n+j) = S L n ++ segment L n j := by
  induction j with
  | zero => simp [segment]
  | succ j ih => rw [Nat.add_succ,S,segment]; unfold value; rw [ih,List.append_assoc]; rfl

theorem segment_add (L : List ℤ) (n j t : ℕ) :
    segment L n (j+t) = segment L n j ++ segment L (n+j) t := by
  induction t with
  | zero => simp [segment]
  | succ t ih =>
    change segment L n (j+t) ++ [value L (n+(j+t))] = segment L n j ++ (segment L (n+j) t ++ [value L ((n+j)+t)])
    rw [ih,List.append_assoc,Nat.add_assoc]

noncomputable def state (W : ℕ) (L : List ℤ) (n : ℕ) := window W (S L n)
def exactAt (W : ℕ) (L : List ℤ) (n : ℕ) := k (state W L n) = k (S L n)

theorem step_state (W : ℕ) (L : List ℤ) (n : ℕ) :
    state W L (n+1) = window W (state W L n ++ [value L n]) :=
  (window_append W (S L n) (value L n)).symm

theorem transfer_steps {W n m t : ℕ} {L : List ℤ}
    (eq : state W L n = state W L m)
    (hn : ∀ i<t, exactAt W L (n+i)) (hm : ∀ i<t, exactAt W L (m+i)) :
    state W L (n+t) = state W L (m+t) ∧ segment L n t = segment L m t := by
  induction t with
  | zero => simpa [segment] using eq
  | succ t ih =>
    obtain ⟨state_eq,seg_eq⟩ := ih (fun i hi => hn i (Nat.lt_succ_of_lt hi))
      (fun i hi => hm i (Nat.lt_succ_of_lt hi))
    have e : value L (n+t) = value L (m+t) := by
      unfold value
      rw [←hn t (Nat.lt_succ_self t),←hm t (Nat.lt_succ_self t),state_eq]
    constructor
    · rw [Nat.add_succ,Nat.add_succ,step_state,step_state,state_eq,e]
    · simp [segment,seg_eq,e]

theorem segment_mem {L : List ℤ} {n j : ℕ} {x : ℤ} (h : x ∈ segment L n j) :
    ∃ i<j, x=value L (n+i) := by
  induction j with
  | zero => simp [segment] at h
  | succ j ih =>
    simp only [segment,List.mem_append,List.mem_singleton] at h
    rcases h with h|h
    · obtain ⟨i,hi,eq⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,eq⟩
    · exact ⟨j,Nat.lt_succ_self j,h⟩

#print axioms Arxiv.«0912.2382».CurlingWindows.transfer_steps
end Arxiv.«0912.2382».CurlingWindows
