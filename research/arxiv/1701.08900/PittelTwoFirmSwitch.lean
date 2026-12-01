import PittelOppositeFirstChoices

/-! A mutually reversed top pair and the two worker votes give two concrete stable assignments. -/

set_option pp.fullNames true

namespace Arxiv.«1701.08900».RankPatterns

def switchSlots {n : ℕ} (hn : 2≤n) (i k j : Fin n) : Fin n :=
  if j=i ∨ j=k then nextSlots hn else firstSlots j

theorem base_valid {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n))
    (hinj : Function.Injective (fun j => r j (firstSlots j))) : Valid r w firstSlots :=
  ⟨hinj,fun _ j hj => (Nat.not_lt_zero j.val hj).elim⟩

theorem switch_held {n : ℕ} {W : Type*} (hn : 2≤n) (r : Rows n W) {i k : Fin n}
    (_hik : i≠k) (hx : r i (firstSlots i)=r k (nextSlots hn))
    (hy : r k (firstSlots k)=r i (nextSlots hn)) (j : Fin n) :
    r j (switchSlots hn i k j)=r (Equiv.swap i k j) (firstSlots (Equiv.swap i k j)) := by
  by_cases hj : j=i
  · subst j; simp [switchSlots,←hy]
  by_cases hk : j=k
  · subst j; simp [switchSlots,←hx]
  · simp [switchSlots,hj,hk,Equiv.swap_apply_of_ne_of_ne]

theorem switch_valid {n : ℕ} {W : Type*} (hn : 2≤n) (r : Rows n W) (w : W → Equiv.Perm (Fin n))
    {i k : Fin n} (hik : i≠k) (hx : r i (firstSlots i)=r k (nextSlots hn))
    (hy : r k (firstSlots k)=r i (nextSlots hn))
    (wx : w (r i (firstSlots i)) k ≤ w (r i (firstSlots i)) i)
    (wy : w (r k (firstSlots k)) i ≤ w (r k (firstSlots k)) k)
    (hinj : Function.Injective (fun j => r j (firstSlots j))) : Valid r w (switchSlots hn i k) := by
  constructor
  · intro j l h
    simp only [switch_held hn r hik hx hy] at h
    exact (Equiv.swap i k).injective (hinj h)
  · intro j v hv
    by_cases hj : j=i ∨ j=k
    · have hz : v=firstSlots j := by
        rw [switchSlots,if_pos hj] at hv
        exact Fin.ext (show v.val=0 by have := (show v.val<1 from hv);omega)
      subst v
      rcases hj with h | h
      · subst j
        exact ⟨k,by simpa [switchSlots] using hx.symm,wx⟩
      · subst j
        exact ⟨i,by simpa [switchSlots] using hy.symm,wy⟩
    · rw [switchSlots,if_neg hj] at hv
      exact (Nat.not_lt_zero _ hv).elim

theorem switch_nonunique {n : ℕ} {W : Type*} (hn : 2≤n) (r : Rows n W) (w : W → Equiv.Perm (Fin n))
    {i k : Fin n} (hik : i≠k) (hx : r i (firstSlots i)=r k (nextSlots hn))
    (hy : r k (firstSlots k)=r i (nextSlots hn))
    (wx : w (r i (firstSlots i)) k ≤ w (r i (firstSlots i)) i)
    (wy : w (r k (firstSlots k)) i ≤ w (r k (firstSlots k)) k)
    (hinj : Function.Injective (fun j => r j (firstSlots j))) : 1<slotCount r w := by
  classical
  let a : {s // Valid r w s} := ⟨firstSlots,base_valid r w hinj⟩
  let b : {s // Valid r w s} := ⟨switchSlots hn i k,switch_valid hn r w hik hx hy wx wy hinj⟩
  have ne : a≠b := by
    intro h
    have H := congrArg (fun z : {s // Valid r w s} => (z.val i).val) h
    simp [a,b,switchSlots,firstSlots,nextSlots] at H
  rw [slotCount,Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨a,b,ne⟩

#print axioms Arxiv.«1701.08900».RankPatterns.switch_valid
#print axioms Arxiv.«1701.08900».RankPatterns.switch_nonunique

end Arxiv.«1701.08900».RankPatterns
