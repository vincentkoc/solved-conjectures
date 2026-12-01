import PittelInverseSquareLaw

/-! Distinct stable rank vectors force a cycle of distinct shared worker labels. -/

set_option pp.fullNames true

namespace Arxiv.«1701.08900».RankPatterns

theorem preferred_successor {n : ℕ} {W : Type*} {r : Rows n W}
    {w : W → Equiv.Perm (Fin n)} {s t : Fin n → Fin n} (hs : Valid r w s)
    (ht : Valid r w t) {i : Fin n} (hi : s i<t i) :
    ∃ k, k≠i ∧ s k<t k ∧ r i (s i)=r k (t k) := by
  obtain ⟨k,hk,hpref⟩ := ht.2 i (s i) hi
  have hne : k≠i := by
    rintro rfl
    exact hi.ne ((r k).injective hk.symm)
  refine ⟨k,hne,?_,hk.symm⟩
  by_contra! h
  rcases h.eq_or_lt with he | hlt
  · exact hne (hs.1 (a₁:=k) (a₂:=i) ((congrArg (r k) he.symm).trans hk))
  · obtain ⟨l,hl,hw⟩ := hs.2 k (t k) hlt
    have hli := hs.1 (a₁:=l) (a₂:=i) (hl.trans hk)
    subst l
    rw [hk] at hw
    exact hne ((w _).injective (le_antisymm hpref hw))

def Shared {n : ℕ} {W : Type*} (r : Rows n W) (a : W) := ∃ i j k l, i≠k ∧ r i j=a ∧ r k l=a

theorem two_shared_of_preferred {n : ℕ} {W : Type*} {r : Rows n W}
    {w : W → Equiv.Perm (Fin n)} {s t : Fin n → Fin n} (hs : Valid r w s)
    (ht : Valid r w t) {i : Fin n} (hi : s i<t i) :
    ∃ a b, a≠b ∧ Shared r a ∧ Shared r b := by
  obtain ⟨k,hki,hk,he⟩ := preferred_successor hs ht hi
  obtain ⟨l,hlk,_,he'⟩ := preferred_successor hs ht hk
  exact ⟨r i (s i),r k (s k),fun h => hki ((hs.1 h).symm),
    ⟨i,s i,k,t k,hki.symm,rfl,he.symm⟩,⟨k,s k,l,t l,hlk.symm,rfl,he'.symm⟩⟩

#print axioms Arxiv.«1701.08900».RankPatterns.preferred_successor
#print axioms Arxiv.«1701.08900».RankPatterns.two_shared_of_preferred

end Arxiv.«1701.08900».RankPatterns
