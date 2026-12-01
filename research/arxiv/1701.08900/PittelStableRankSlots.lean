import PittelTopRankCutoff

/-! Count stable assignments from the first n workers in each firm's order. -/

set_option pp.fullNames true
open StableMarriage.Unbalanced

namespace Arxiv.«1701.08900».RankPatterns

def Valid {n : ℕ} {W : Type*} (rows : Fin n → Fin n ↪ W)
    (worker : W → Equiv.Perm (Fin n)) (s : Fin n → Fin n) : Prop :=
  Function.Injective (fun i => rows i (s i)) ∧
    ∀ i r, r < s i → ∃ k, rows k (s k) = rows i r ∧ worker (rows i r) k ≤ worker (rows i r) i

noncomputable def slotCount {n : ℕ} {W : Type*} (rows : Fin n → Fin n ↪ W)
    (worker : W → Equiv.Perm (Fin n)) : ℕ := Nat.card {s // Valid rows worker s}

def stableSlot {n m : ℕ} {p : Profile n m} {μ : Matching n m} (hs : IsStable p μ)
    (i : Fin n) : Fin n := ⟨(p.firmRank i (μ i)).val,stable_rank_lt hs i⟩

theorem top_stableSlot {n m : ℕ} (h : n ≤ m) {p : Profile n m} {μ : Matching n m}
    (hs : IsStable p μ) (i : Fin n) : topRow h p i (stableSlot hs i) = μ i := by
  apply (p.firmRank i).injective
  exact Fin.ext (rank_topRow h p i (stableSlot hs i))

theorem valid_of_stable {n m : ℕ} (h : n ≤ m) {p : Profile n m} {μ : Matching n m}
    (hs : IsStable p μ) : Valid (topRow h p) p.workerRank (stableSlot hs) := by
  constructor
  · simpa only [top_stableSlot h hs] using μ.injective
  · intro i r hr
    simp only [top_stableSlot h hs]
    have hprefer : p.firmRank i (topRow h p i r) < p.firmRank i (μ i) := by
      change (p.firmRank i (topRow h p i r)).val < (stableSlot hs i).val
      rwa [rank_topRow]
    by_contra! hypoth
    apply hs i (topRow h p i r)
    exact ⟨fun e => (ne_of_lt hprefer) (congrArg (p.firmRank i) e.symm),hprefer,hypoth⟩

def fromSlot {n m : ℕ} (h : n ≤ m) (p : Profile n m) {s : Fin n → Fin n}
    (hv : Valid (topRow h p) p.workerRank s) : Matching n m := ⟨fun i => topRow h p i (s i),hv.1⟩

theorem stable_of_valid {n m : ℕ} (h : n ≤ m) (p : Profile n m) {s : Fin n → Fin n}
    (hv : Valid (topRow h p) p.workerRank s) : IsStable p (fromSlot h p hv) := by
  intro i j block
  obtain ⟨_,hp,hw⟩ := block
  have hless : (p.firmRank i j).val < (s i).val :=
    (show (p.firmRank i j).val < (p.firmRank i (topRow h p i (s i))).val from hp).trans_le
      (rank_topRow h p i (s i)).le
  let r : Fin n := ⟨(p.firmRank i j).val, hless.trans (s i).isLt⟩
  have hj : topRow h p i r = j := (p.firmRank i).injective (Fin.ext (rank_topRow h p i r))
  obtain ⟨k,hk,hk'⟩ := hv.2 i r hless
  rw [hj] at hk hk'
  exact (not_lt_of_ge hk') (hw k hk)

def slotEquiv {n m : ℕ} (h : n ≤ m) (p : Profile n m) :
    {μ : Matching n m // IsStable p μ} ≃ {s // Valid (topRow h p) p.workerRank s} where
  toFun μ := ⟨stableSlot μ.2,valid_of_stable h μ.2⟩
  invFun s := ⟨fromSlot h p s.2,stable_of_valid h p s.2⟩
  left_inv μ := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact top_stableSlot h μ.2 i
  right_inv s := by
    apply Subtype.ext
    funext i
    exact Fin.ext (rank_topRow h p i (s.val i))

theorem number_eq_slots {n m : ℕ} (h : n ≤ m) (p : Profile n m) :
    numStableMatchings p = slotCount (topRow h p) p.workerRank := by
  classical
  simpa only [numStableMatchings,slotCount,Nat.card_eq_fintype_card] using
    Fintype.card_congr (slotEquiv h p)

#print axioms Arxiv.«1701.08900».RankPatterns.slotEquiv
#print axioms Arxiv.«1701.08900».RankPatterns.number_eq_slots

end Arxiv.«1701.08900».RankPatterns
