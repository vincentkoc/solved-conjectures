import CurlingRepeatedStates
import Mathlib.Data.Fintype.Pigeonhole

/-! A quantitative obstruction to every fixed suffix length in the curling iteration. -/
namespace Arxiv.«0912.2382».CurlingWindows

def horizon (W : ℕ) := W+(W+2)*(W+1)^W

theorem state_is_segment (W n : ℕ) (L : List ℤ) :
    state W L (n+W) = segment L n W := by
  rw [state,iterate_segment,window,List.length_append,segment_length,Nat.add_sub_cancel,List.drop_left]

theorem segment_ext {L : List ℤ} {n m t : ℕ}
    (h : ∀ j<t, value L (n+j) = value L (m+j)) : segment L n t = segment L m t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [segment,segment,ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),h t (Nat.lt_succ_self t)]

theorem window_obstruction (L : List ℤ) (A W : ℕ) :
    ∃ i ≤ horizon W, ¬ exactAt W L (A+i) := by
  classical
  by_contra! all
  let B := (W+1)^W
  have span : W+B+(W+1)*B = horizon W := by unfold horizon B; ring
  have bounded (i : Fin (B+1)) (j : Fin W) : k (S L ((A+i.val)+j.val)) < W+1 := by
    have e := all (i.val+j.val) (by
      have := i.isLt;have := j.isLt
      omega)
    rw [←Nat.add_assoc] at e
    rw [←e]
    have h := k_le_length (state W L ((A+i.val)+j.val))
    rw [state,window_length] at h
    change k (window W _) < _
    omega
  let f (i : Fin (B+1)) (j : Fin W) : Fin (W+1) := ⟨_,bounded i j⟩
  have pigeon := Fintype.exists_ne_map_eq_of_card_lt f (by simp [B])
  have sorted : ∃ i j : Fin (B+1), i<j ∧ f i=f j := by
    obtain ⟨i,j,ne,eq⟩ := pigeon
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,j,lt,eq⟩
    · exact ⟨j,i,gt,eq.symm⟩
  obtain ⟨i,j,lt,eq⟩ := sorted
  have same : segment L (A+i.val) W = segment L (A+j.val) W := by
    apply segment_ext
    intro s hs
    have e := congrArg Fin.val (congrFun eq ⟨s,hs⟩)
    change k (S L (A+i.val+s)) = k (S L (A+j.val+s)) at e
    exact congrArg Int.ofNat e
  let n := A+i.val+W
  let p := j.val-i.val
  have hlt : i.val<j.val := lt
  have pp : 0<p := by dsimp [p];omega
  have np : n+p = A+j.val+W := by dsimp [n,p];omega
  have restart : state W L n = state W L (n+p) := by
    rw [np];dsimp [n];rw [state_is_segment,state_is_segment]; exact same
  obtain ⟨t,ht,fail⟩ := obstruction_at_repeat pp restart
  have pB : p≤B := by have := j.isLt;dsimp [p];omega
  have le := ht.trans (Nat.mul_le_mul_left (W+1) pB)
  have a := all (i.val+W+t) (by have := i.isLt;omega)
  exact fail (by simpa [n,Nat.add_assoc] using a)

theorem long_witness (L : List ℤ) (hL : L≠[]) (A W : ℕ) (hW : 0<W) :
    ∃ i ≤ horizon W, ∀ Y : List ℤ, Y≠[] →
      (List.replicate (k (S L (A+i))) Y).flatten <:+ S L (A+i) →
      W < k (S L (A+i))*Y.length := by
  obtain ⟨i,hi,fail⟩ := window_obstruction L A W
  refine ⟨i,hi,fun Y hy suf => ?_⟩
  by_contra! le
  exact fail ((exact_window_iff (S_ne_nil hL _) hW).mpr ⟨Y,hy,suf,le⟩)

#print axioms Arxiv.«0912.2382».CurlingWindows.window_obstruction
#print axioms Arxiv.«0912.2382».CurlingWindows.long_witness
end Arxiv.«0912.2382».CurlingWindows
