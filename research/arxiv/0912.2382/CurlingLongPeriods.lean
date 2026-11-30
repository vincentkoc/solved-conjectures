import CurlingWitnessHorizon

/-! A bounded recurrence window or a long maximizing block, for the original curling orbit. -/
namespace Arxiv.«0912.2382».CurlingWindows

private theorem repetitions_count (v : ℤ) (Y : List ℤ) (r : ℕ) :
    (List.replicate r Y).flatten.count v = r*Y.count v := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ,List.count_append,ih,Nat.succ_mul,Nat.add_comm]

theorem curl_le_last_multiplicity (L : List ℤ) (v : ℤ) :
    k (L++[v]) ≤ L.count v + 1 := by
  let r := k (L++[v])
  have pos : 0<r := one_le_k (by simp)
  obtain ⟨X,Y,hy,eq⟩ := k_attained (show L++[v]≠[] by simp)
  change L++[v] = X ++ (List.replicate r Y).flatten at eq
  have last := congrArg List.getLast? eq
  rw [List.getLast?_append,List.getLast?_append,List.getLast?_flatten_replicate pos.ne'] at last
  have mem : v ∈ Y := by
    obtain ⟨z,hz⟩ : ∃ z, Y.getLast? = some z := by
      cases h : Y.getLast? with
      | none => simp_all
      | some z => exact ⟨z,rfl⟩
    have ev : z=v := by simpa [hz] using last.symm
    exact ev ▸ List.mem_of_getLast? hz
  have cnt := congrArg (List.count v) eq
  rw [List.count_append,List.count_append,repetitions_count] at cnt
  simp only [List.count_singleton_self] at cnt
  have le := Nat.mul_le_mul_left r (List.one_le_count_iff.mpr mem)
  change r ≤ _
  simp only [Nat.mul_one] at le
  omega

theorem alphabet_until (L : List ℤ) (n : ℕ) (avoid : ∀ i ≤ n, k (S L i) ≠ 1) :
    ∀ x ∈ S L n, x ∈ L := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    have prev := ih (fun i hi => avoid i (Nat.le_succ_of_le hi))
    have keep : (k (S L n):ℤ) ∈ S L n := by
      by_contra h
      have cnt := curl_le_last_multiplicity (S L n) (k (S L n))
      rw [List.count_eq_zero.mpr h] at cnt
      have pos := one_le_k (show S L n ++ [(k (S L n):ℤ)] ≠ [] by simp)
      exact avoid (n+1) le_rfl (Nat.le_antisymm cnt pos)
    intro x hx
    rcases (List.mem_append.mp hx) with old|new
    · exact prev x old
    · have e : x = (k (S L n):ℤ) := by simpa using new
      exact e ▸ prev _ keep

def seedBound (L : List ℤ) : ℕ := L.foldr (fun z m => max z.toNat m) 1

theorem seed_bound {v : ℤ} {L : List ℤ} (h : v ∈ L) : v.toNat ≤ seedBound L := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem seed_pos (L : List ℤ) : 0<seedBound L := by
  induction L with
  | nil => decide
  | cons x L ih => exact ih.trans_le (le_max_right _ _)

theorem reach_one_or_long_blocks (L : List ℤ) (hL : L≠[]) (A r : ℕ) (hr : 0<r) :
    let W := seedBound L*r
    (∃ n ≤ A+horizon W+1, k (S L n)=1) ∨
      ∃ i ≤ horizon W, ∀ Y : List ℤ, Y≠[] →
        (List.replicate (k (S L (A+i))) Y).flatten <:+ S L (A+i) → r<Y.length := by
  dsimp only
  classical
  by_cases hit : ∃ n ≤ A+horizon (seedBound L*r)+1, k (S L n)=1
  · exact Or.inl hit
  push Not at hit
  right
  have sp := seed_pos L
  obtain ⟨i,hi,big⟩ := long_witness L hL A (seedBound L*r) (Nat.mul_pos sp hr)
  refine ⟨i,hi,fun Y hy suf => ?_⟩
  have letter : (k (S L (A+i)):ℤ) ∈ L := alphabet_until L (A+i+1)
    (fun j hj => hit j (by omega)) _ (by simp [S])
  have bound : k (S L (A+i)) ≤ seedBound L := by simpa using seed_bound letter
  by_contra! le
  exact (big Y hy suf).not_ge (Nat.mul_le_mul bound le)

theorem termination_of_short_run (L : List ℤ) (hL : L≠[]) (A r : ℕ) (hr : 0<r)
    (short : ∀ i ≤ horizon (seedBound L*r), ∃ Y : List ℤ, Y≠[] ∧
      (List.replicate (k (S L (A+i))) Y).flatten <:+ S L (A+i) ∧ Y.length ≤ r) :
    ∃ n ≤ A+horizon (seedBound L*r)+1, k (S L n)=1 := by
  rcases reach_one_or_long_blocks L hL A r hr with hit | ⟨i,hi,all⟩
  · exact hit
  · obtain ⟨Y,hy,suf,le⟩ := short i hi
    exact ((all Y hy suf).not_ge le).elim

theorem original_type : (type_of% Arxiv.«0912.2382».curling_number_conjecture) ↔
    ∀ L : List ℤ, L≠[] → ∃ n : ℕ, k (S L n)=1 := Iff.rfl

#print axioms Arxiv.«0912.2382».CurlingWindows.termination_of_short_run
#print axioms Arxiv.«0912.2382».CurlingWindows.original_type
#print axioms Arxiv.«0912.2382».CurlingWindows.curl_le_last_multiplicity
#print axioms Arxiv.«0912.2382».CurlingWindows.reach_one_or_long_blocks
end Arxiv.«0912.2382».CurlingWindows
