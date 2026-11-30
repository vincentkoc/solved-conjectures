import CurlingStateEvolution

/-! Repeating an exact suffix state forces repeated output blocks. -/
namespace Arxiv.«0912.2382».CurlingWindows

theorem repeated_blocks {W n p : ℕ} {L : List ℤ} (eq : state W L n = state W L (n+p))
    (r : ℕ) (exactRun : ∀ i<r*p, exactAt W L (n+i)) :
    state W L (n+r*p) = state W L n ∧
    segment L n (r*p) = (List.replicate r (segment L n p)).flatten := by
  induction r with
  | zero => simp [segment]
  | succ r ih =>
    have all := exactRun
    rw [Nat.succ_mul] at all ⊢
    obtain ⟨back,hrep⟩ := ih (fun i hi => all i (by omega))
    obtain ⟨endEq,word⟩ := transfer_steps (t:=p) back (fun i hi => by
      simpa [Nat.add_assoc] using all (r*p+i) (by omega)) (fun i hi => all i (by omega))
    constructor
    · rw [←Nat.add_assoc]
      exact endEq.trans eq.symm
    · rw [segment_add,hrep,word,List.replicate_succ',List.flatten_append]
      simp

theorem obstruction_at_repeat {W n p : ℕ} {L : List ℤ} (hp : 0<p)
    (eq : state W L n = state W L (n+p)) :
    ∃ i ≤ (W+1)*p, ¬ exactAt W L (n+i) := by
  by_contra! good
  let r := W+1
  have word := (repeated_blocks eq r (fun i hi => good i hi.le)).2
  have non : segment L n p ≠ [] := by
    intro h
    have := segment_length L n p
    simp [h] at this
    omega
  have suf : (List.replicate r (segment L n p)).flatten <:+ S L (n+r*p) := by
    rw [iterate_segment,word]
    exact List.suffix_append _ _
  have low := power_le_curl non suf
  have localEq := good (r*p) le_rfl
  rw [←localEq] at low
  have lt : k (state W L (n+r*p)) ≤ W := (k_le_length _).trans (by
    rw [state,window_length]; exact min_le_left _ _)
  omega

#print axioms Arxiv.«0912.2382».CurlingWindows.obstruction_at_repeat
end Arxiv.«0912.2382».CurlingWindows
