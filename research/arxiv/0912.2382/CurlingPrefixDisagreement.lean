import CurlingBoundedWindows

/-! A change caused by prepending one symbol requires a repetition covering the entire extended word. -/

set_option pp.fullNames true

namespace Arxiv.«0912.2382».PrefixLaws

open CurlingWindows

theorem whole_power {L : List ℤ} {a : ℤ} (hne : L ≠ []) (jump : k L ≠ k (a::L)) :
    ∃ Y : List ℤ, Y ≠ [] ∧ 2 ≤ k (a::L) ∧ a::L = (List.replicate (k (a::L)) Y).flatten := by
  have mono := curl_suffix (show L <:+ a::L from ⟨[a],rfl⟩)
  have lo := one_le_k hne
  obtain ⟨X,Y,hy,word⟩ := k_attained (L:=a::L) (by simp)
  cases X with
  | nil => exact ⟨Y,hy,by omega,by simpa using word⟩
  | cons b X =>
    have tail := congrArg List.tail word
    have suc : (List.replicate (k (a::L)) Y).flatten <:+ L := ⟨X,by simpa using tail.symm⟩
    have le := power_le_curl hy suc
    omega

def agree (T : ℕ) (a : ℤ) (L : List ℤ) : Prop :=
  ∀ j < T, k (S (a::L) j) = k (S L j)

theorem same_history {a : ℤ} {L : List ℤ} {T : ℕ} (h : agree T a L) :
    S (a::L) T = a::S L T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have prev := ih (fun j hj => h j (by omega))
    have out := h T (by omega)
    rw [prev] at out
    simp only [S,prev,List.cons_append,out]

theorem first_disagreement {a : ℤ} {L : List ℤ} {T : ℕ} (hne : L ≠ []) (h : ¬agree T a L) :
    ∃ j < T, ∃ Y : List ℤ, ∃ r : ℕ, Y ≠ [] ∧ 2 ≤ r ∧
      S (a::L) j = (List.replicate r Y).flatten := by
  classical
  change ¬∀ j < T, _ at h
  push Not at h
  let j := Nat.find h
  have hj := Nat.find_spec h
  have prev : agree j a L := by
    intro i hi
    by_contra ne
    exact Nat.find_min h hi ⟨by have := hj.1; change i < j at hi; omega,ne⟩
  have eq := same_history prev
  have ne : k (S L j) ≠ k (a :: S L j) := by
    rw [←eq]
    exact Ne.symm hj.2
  obtain ⟨Y,hy,hr,w⟩ := whole_power (S_ne_nil hne j) ne
  exact ⟨j,hj.1,Y,_,hy,hr,eq.trans w⟩

#print axioms Arxiv.«0912.2382».PrefixLaws.whole_power
#print axioms Arxiv.«0912.2382».PrefixLaws.same_history
#print axioms Arxiv.«0912.2382».PrefixLaws.first_disagreement

end Arxiv.«0912.2382».PrefixLaws
