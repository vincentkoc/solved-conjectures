import PittelDoubleCollisionFibres

/-! A second stable assignment at excess two must interchange two opposite first choices. -/

set_option pp.fullNames true

namespace Arxiv.«1701.08900».RankPatterns

theorem skipped_occurs_twice {n : ℕ} {W : Type*} {r : Rows n W} {w : W → Equiv.Perm (Fin n)}
    {t : Fin n → Fin n} (ht : Valid r w t) {i j : Fin n} (h : j<t i) : Shared r (r i j) := by
  obtain ⟨k,hk,_⟩ := ht.2 i j h
  exact ⟨i,j,k,t k,fun he => h.ne ((r i).injective (by simpa only [←he] using hk.symm)),rfl,hk⟩

theorem first_two_of_binary_skip {n : ℕ} {W : Type*} (hn : 2≤n)
    {r : Rows n W} {w : W → Equiv.Perm (Fin n)} {t : Fin n → Fin n} (ht : Valid r w t)
    {i s : Fin n} (h : s<t i)
    (only : ∀ a, Shared r a → a=r i s ∨ a=r i (t i)) :
    s=firstSlots i ∧ t i=nextSlots hn := by
  have unique j (hj : j<t i) : j=s := by
    rcases only _ (skipped_occurs_twice ht hj) with he | he
    · exact (r i).injective he
    · exact (hj.ne ((r i).injective he)).elim
  have z : firstSlots i<t i := by change 0<(t i).val; exact Nat.zero_lt_of_lt h
  have h₀ := unique _ z
  refine ⟨h₀.symm,Fin.ext ?_⟩
  have h₁ : ¬1<(t i).val := by
    intro hl
    have eq := (unique (nextSlots hn) hl).trans h₀.symm
    have := congrArg Fin.val eq
    contradiction
  change (t i).val=1
  have := (show 0<(t i).val from z)
  omega

theorem tight_switch {n d : ℕ} (hn : 2≤n) (hd : n^2≤d+2)
    (r : Rows n (Fin d)) (hc : Covers r) (w : Fin d → Equiv.Perm (Fin n))
    {s t : Fin n → Fin n} (hs : Valid r w s) (ht : Valid r w t) {i : Fin n} (hi : s i<t i) :
    ∃ k, k≠i ∧ s i=firstSlots i ∧ t i=nextSlots hn ∧ s k=firstSlots k ∧ t k=nextSlots hn ∧
      r i (s i)=r k (t k) ∧ r k (s k)=r i (t i) := by
  obtain ⟨k,hki,hk,ex⟩ := preferred_successor hs ht hi
  obtain ⟨l,hlk,hl,ey⟩ := preferred_successor hs ht hk
  let g := fun z : Fin n × Fin n => r z.1 z.2
  have surj : Function.Surjective g := by
    intro a; obtain ⟨j,v,h⟩ := hc a; exact ⟨(j,v),h⟩
  have card : Fintype.card (Fin n × Fin n)≤Fintype.card (Fin d)+2 := by simpa [pow_two] using hd
  have different : r i (s i)≠r k (s k) := fun e => hki ((hs.1 e).symm)
  have names a (ha : Shared r a) : a=r i (s i) ∨ a=r k (s k) := by
    obtain ⟨j,v,j',v',hne,h₁,h₂⟩ := ha
    have H := shared_names_exhausted g surj card
      (u:=(i,s i)) (v:=(k,t k)) (p:=(k,s k)) (q:=(l,t l))
      (fun e => hki (congrArg Prod.fst e).symm) (fun e => hlk (congrArg Prod.fst e).symm)
      ex ey different (x:=(j,v)) (y:=(j',v')) (fun e => hne (congrArg Prod.fst e)) (h₁.trans h₂.symm)
    simpa only [g,h₁] using H
  obtain ⟨l',hll,_,el⟩ := preferred_successor hs ht hl
  have shared : Shared r (r l (s l)) := ⟨l,s l,l',t l',hll.symm,rfl,el.symm⟩
  have hli : l=i := (names _ shared).elim (fun e => hs.1 e) (fun e => (hlk (hs.1 e)).elim)
  subst l
  obtain ⟨si,ti⟩ := first_two_of_binary_skip hn ht hi (fun a h => by simpa only [←ey] using names a h)
  obtain ⟨sk,tk⟩ := first_two_of_binary_skip hn ht hk (fun a h => by
    simpa only [←ex] using (names a h).symm)
  exact ⟨k,hki,si,ti,sk,tk,ex,ey⟩

#print axioms Arxiv.«1701.08900».RankPatterns.first_two_of_binary_skip
#print axioms Arxiv.«1701.08900».RankPatterns.tight_switch

end Arxiv.«1701.08900».RankPatterns
