import FormalConjectures.Arxiv.«1701.08900».SecondMoment

/-! Every stable firm--worker edge lies in the firm's first n ranks. -/

set_option pp.fullNames true
open StableMarriage.Unbalanced

namespace Arxiv.«1701.08900».RankPatterns

theorem occupied_of_preferred {n m : ℕ} {p : Profile n m} {μ : Matching n m}
    (hs : IsStable p μ) {i : Fin n} {j : Fin m} (hj : p.firmRank i j < p.firmRank i (μ i)) :
    ∃ k, μ k=j := by
  by_contra! h
  exact hs i j ⟨h i,hj,fun k hk => False.elim (h k hk)⟩

theorem stable_rank_lt {n m : ℕ} {p : Profile n m} {μ : Matching n m}
    (hs : IsStable p μ) (i : Fin n) : (p.firmRank i (μ i)).val < n := by
  let r := p.firmRank i (μ i)
  let j (t : Fin (r.val+1)) := (p.firmRank i).symm ⟨t.val, by have := r.isLt; omega⟩
  have rank (t : Fin (r.val+1)) : (p.firmRank i (j t)).val = t.val := by simp [j]
  have occupied (t : Fin (r.val+1)) : ∃ k, μ k=j t := by
    by_cases he : t.val=r.val
    · refine ⟨i,(p.firmRank i).injective (Fin.ext ?_)⟩
      rw [rank,he]
    · apply occupied_of_preferred hs (i:=i)
      change (p.firmRank i (j t)).val < r.val
      rw [rank]
      omega
  choose owner howner using occupied
  have hinj : Function.Injective owner := by
    intro a b h
    apply Fin.ext
    rw [←rank a,←rank b,←howner,←howner,h]
  have h := Fintype.card_le_of_injective owner hinj
  simpa [r] using h

def topRow {n m : ℕ} (h : n ≤ m) (p : Profile n m) (i : Fin n) : Fin n ↪ Fin m where
  toFun r := (p.firmRank i).symm (r.castLE h)
  inj' _ _ e := Fin.ext (congrArg (fun t : Fin m => t.val) ((p.firmRank i).symm.injective e))

theorem rank_topRow {n m : ℕ} (h : n ≤ m) (p : Profile n m) (i r : Fin n) :
    (p.firmRank i (topRow h p i r)).val = r.val := by
  change ((p.firmRank i) ((p.firmRank i).symm (r.castLE h))).val=r.val
  rw [Equiv.apply_symm_apply]
  rfl

#print axioms Arxiv.«1701.08900».RankPatterns.stable_rank_lt
#print axioms Arxiv.«1701.08900».RankPatterns.rank_topRow

end Arxiv.«1701.08900».RankPatterns
