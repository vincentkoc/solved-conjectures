import PittelUniformFibreAverages

/-! Uniform full preference orders project to uniform injective initial rank lists. -/

set_option pp.fullNames true
open StableMarriage.Unbalanced

namespace Arxiv.«1701.08900».RankPatterns

def prefixRows {n m : ℕ} (h : n ≤ m) (r : Fin n → Equiv.Perm (Fin m)) : Rows n (Fin m) :=
  fun i => (Fin.castLEEmb h).trans (r i).symm.toEmbedding

def renameRanks {n m : ℕ} (e : Fin n → Equiv.Perm (Fin m)) :
    (Fin n → Equiv.Perm (Fin m)) ≃ (Fin n → Equiv.Perm (Fin m)) where
  toFun r i := (e i).symm.trans (r i)
  invFun r i := (e i).trans (r i)
  left_inv r := by funext i; ext x; simp
  right_inv r := by funext i; ext x; simp

theorem prefix_fibres {n m : ℕ} (h : n ≤ m) (a b : Rows n (Fin m)) :
    Nonempty ({x // prefixRows h x=a} ≃ {x // prefixRows h x=b}) := by
  classical
  choose e he using fun i => Equiv.Perm.exists_extending_pair (a i) (b i)
    (a i).injective (b i).injective
  refine ⟨Equiv.subtypeEquiv (renameRanks e) (fun x => ?_)⟩
  constructor
  · intro H
    funext i
    apply Function.Embedding.ext
    intro j
    change e i (prefixRows h x i j)=b i j
    rw [H,he]
  · intro H
    funext i
    apply Function.Embedding.ext
    intro j
    apply (e i).injective
    rw [he]
    exact congrArg (fun r : Rows n (Fin m) => r i j) H

def profileEquiv (n m : ℕ) :
    ((Fin n → Equiv.Perm (Fin m)) × (Fin m → Equiv.Perm (Fin n))) ≃ Profile n m where
  toFun x := ⟨x.1,x.2⟩
  invFun x := (x.firmRank,x.workerRank)
  left_inv _ := rfl
  right_inv _ := rfl

theorem profile_average {n m : ℕ} (h : n ≤ m) (f : ℕ → ℝ) :
    avg (fun p : Profile n m => f (numStableMatchings p)) =
      avg (fun r : Rows n (Fin m) => avg (fun w => f (slotCount r w))) := by
  rw [← avg_equiv (profileEquiv n m)]
  refine (avg_prod (fun r w => f (numStableMatchings (Profile.mk r w)))).trans ?_
  change avg (fun r => avg (fun w => f (numStableMatchings (Profile.mk r w)))) = _
  simp_rw [number_eq_slots h]
  exact avg_pullback (prefixRows h) (prefix_fibres h)
    (fun r => avg (fun w => f (slotCount r w)))

#print axioms Arxiv.«1701.08900».RankPatterns.prefix_fibres
#print axioms Arxiv.«1701.08900».RankPatterns.profile_average

end Arxiv.«1701.08900».RankPatterns
