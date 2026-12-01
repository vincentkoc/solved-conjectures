import PittelRankHistogram

/-! A worker holds the best proposal among the firms' initial rank segments. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

abbrev Prefix (n : ℕ) := Fin n → Fin (n+1)

def Offered {n : ℕ} {W : Type*} (r : Rows n W) (t : Prefix n) (i : Fin n) (x : W) : Prop :=
  ∃ j, j.val < (t i).val ∧ r i j=x

def Held {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n))
    (t : Prefix n) (i : Fin n) (x : W) : Prop :=
  Offered r t i x ∧ ∀ k, Offered r t k x → w x i ≤ w x k

def Scarce {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n)) (t : Prefix n) : Prop :=
  ∀ i x y, Held r w t i x → Held r w t i y → x=y

theorem held_unique_firm {n : ℕ} {W : Type*} {r : Rows n W} {w : W → Equiv.Perm (Fin n)}
    {t : Prefix n} {i k : Fin n} {x : W} (h : Held r w t i x) (h' : Held r w t k x) : i=k :=
  (w x).injective (le_antisymm (h.2 k h'.1) (h'.2 i h.1))

theorem offered_is_held {n : ℕ} {W : Type*} {r : Rows n W} (w : W → Equiv.Perm (Fin n))
    {t : Prefix n} {i : Fin n} {x : W} (h : Offered r t i x) : ∃ k, Held r w t k x := by
  classical
  let s := univ.filter (fun j => Offered r t j x)
  have nonempty : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨k,hk,hm⟩ := s.exists_min_image (w x) nonempty
  exact ⟨k,(mem_filter.mp hk).2,fun j hj => hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem unheld_has_rank {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n))
    (t : Prefix n) (hs : Scarce r w t) (i : Fin n) (hi : ∀ x, ¬Held r w t i x) :
    (t i).val<n := by
  classical
  by_contra! h
  have each (j : Fin n) : ∃ k : {k : Fin n // k≠i}, Held r w t k.val (r i j) := by
    obtain ⟨k,hk⟩ := offered_is_held w (show Offered r t i (r i j) from ⟨j,lt_of_lt_of_le j.isLt h,rfl⟩)
    exact ⟨⟨k,fun e => hi _ (e ▸ hk)⟩,hk⟩
  choose k hk using each
  have inj : Function.Injective k := by
    intro j j' he
    exact (r i).injective (hs _ _ _ (hk j) (he.symm ▸ hk j'))
  have H := Fintype.card_le_of_injective k inj
  simp only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin] at H
  have := i.isLt
  omega

def advance {n : ℕ} (t : Prefix n) (i : Fin n) (h : (t i).val<n) : Prefix n :=
  Function.update t i ⟨(t i).val+1,by omega⟩

theorem offered_advance {n : ℕ} {W : Type*} (r : Rows n W) (t : Prefix n)
    (i : Fin n) (h : (t i).val<n) (k : Fin n) (x : W) :
    Offered r (advance t i h) k x ↔ Offered r t k x ∨ k=i ∧ r i ⟨(t i).val,h⟩=x := by
  by_cases e : k=i
  · subst k
    simp only [Offered,advance,Function.update_self,true_and]
    constructor
    · rintro ⟨j,hj,hx⟩
      by_cases he : j.val=(t i).val
      · right; rwa [←(show j=⟨(t i).val,h⟩ from Fin.ext he)]
      · exact Or.inl ⟨j,by change j.val<(t i).val+1 at hj;omega,hx⟩
    · rintro (⟨j,hj,hx⟩ | hx)
      · exact ⟨j,Nat.lt_succ_of_lt hj,hx⟩
      · exact ⟨⟨(t i).val,h⟩,Nat.lt_succ_self _,hx⟩
  · simp [Offered,advance,e]

theorem advance_scarce {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n))
    (t : Prefix n) (hs : Scarce r w t) (i : Fin n) (hi : ∀ x, ¬Held r w t i x)
    (h : (t i).val<n) : Scarce r w (advance t i h) := by
  have old {k : Fin n} {x : W} (hx : Held r w (advance t i h) k x) :
      Held r w t k x ∨ k=i ∧ r i ⟨(t i).val,h⟩=x := by
    rcases (offered_advance r t i h k x).mp hx.1 with ho | hn
    · exact Or.inl ⟨ho,fun l hl => hx.2 l ((offered_advance r t i h l x).mpr (Or.inl hl))⟩
    · exact Or.inr hn
  intro k x y hx hy
  rcases old hx with hxold | hxnew
  · rcases old hy with hyold | hynew
    · exact hs k x y hxold hyold
    · exact (hi x (hynew.1 ▸ hxold)).elim
  · rcases old hy with hyold | hynew
    · exact (hi y (hxnew.1 ▸ hyold)).elim
    · exact hxnew.2.symm.trans hynew.2

#print axioms Arxiv.«1701.08900».RankPatterns.unheld_has_rank
#print axioms Arxiv.«1701.08900».RankPatterns.advance_scarce

end Arxiv.«1701.08900».RankPatterns
