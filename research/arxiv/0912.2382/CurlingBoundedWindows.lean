import FormalConjectures.Arxiv.«0912.2382».CurlingNumberConjecture

/-! Which maximizing repetitions can be read from a bounded suffix? -/
namespace Arxiv.«0912.2382».CurlingWindows

def window (W : ℕ) (L : List ℤ) := L.drop (L.length-W)

theorem window_suffix (W : ℕ) (L : List ℤ) : window W L <:+ L := List.drop_suffix _ _

theorem window_length (W : ℕ) (L : List ℤ) :
    (window W L).length = min W L.length := by simp [window];omega

theorem power_le_curl {L Y : List ℤ} {r : ℕ} (hy : Y≠[])
    (h : (List.replicate r Y).flatten <:+ L) : r ≤ k L := by
  obtain ⟨X,h⟩ := h
  exact le_csSup (bddAbove_exponents L) ⟨X,Y,hy,h.symm⟩

theorem curl_suffix {L T : List ℤ} (h : T <:+ L) : k T ≤ k L := by
  by_cases hn : T=[]
  · have := k_le_length T
    simp [hn] at this
    simp [hn,this]
  obtain ⟨X,Y,hy,eq⟩ := k_attained hn
  exact power_le_curl hy ((show (List.replicate (k T) Y).flatten <:+ T from ⟨X,eq.symm⟩).trans h)

theorem exact_window_iff {W : ℕ} {L : List ℤ} (hL : L≠[]) (hW : 0<W) :
    k (window W L) = k L ↔
      ∃ Y : List ℤ, Y≠[] ∧ (List.replicate (k L) Y).flatten <:+ L ∧ k L*Y.length ≤ W := by
  have len := window_length W L
  have non : window W L ≠ [] := by
    have := List.length_pos_iff.mpr hL
    intro eq
    rw [eq] at len
    simp at len
    omega
  constructor
  · intro eq
    obtain ⟨X,Y,hy,word⟩ := k_attained non
    rw [eq] at word
    have suf : (List.replicate (k L) Y).flatten <:+ window W L := ⟨X,word.symm⟩
    refine ⟨Y,hy,suf.trans (window_suffix W L),?_⟩
    have le := suf.length_le
    simp at le
    omega
  · rintro ⟨Y,hy,suf,le⟩
    apply Nat.le_antisymm (curl_suffix (window_suffix W L))
    apply power_le_curl hy
    apply List.suffix_of_suffix_length_le suf (window_suffix W L)
    have le' := suf.length_le
    simp at le' ⊢
    omega

theorem window_append (W : ℕ) (L : List ℤ) (v : ℤ) :
    window W (window W L ++ [v]) = window W (L++[v]) := by
  have h : window W L ++ [v] <:+ L++[v] := by
    obtain ⟨X,e⟩ := window_suffix W L
    exact ⟨X,by simpa [List.append_assoc] using congrArg (· ++ [v]) e⟩
  have ha := (window_suffix W (window W L++[v])).trans h
  have hb := window_suffix W (L++[v])
  have eq : (window W (window W L++[v])).length = (window W (L++[v])).length := by
    simp [window_length]
    omega
  exact (List.suffix_of_suffix_length_le ha hb eq.le).eq_of_length eq

#print axioms Arxiv.«0912.2382».CurlingWindows.exact_window_iff
#print axioms Arxiv.«0912.2382».CurlingWindows.window_append
end Arxiv.«0912.2382».CurlingWindows
