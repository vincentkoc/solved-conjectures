import PittelTwoFirmSwitch

/-! Exact multiplicity criterion at the first rank-support size allowing two stable matchings. -/

set_option pp.fullNames true

namespace Arxiv.«1701.08900».RankPatterns

def ReversedPair {n : ℕ} {W : Type*} (hn : 2≤n) (r : Rows n W) (i k : Fin n) : Prop :=
  r i (firstSlots i)=r k (nextSlots hn) ∧ r k (firstSlots k)=r i (nextSlots hn)

def VotesForSwitch {n : ℕ} {W : Type*} (r : Rows n W) (w : W → Equiv.Perm (Fin n))
    (i k : Fin n) : Prop :=
  w (r i (firstSlots i)) k ≤ w (r i (firstSlots i)) i ∧
    w (r k (firstSlots k)) i ≤ w (r k (firstSlots k)) k

theorem first_injective_of_tight_pair {n d : ℕ} (hn : 2≤n) (hd : n^2≤d+2)
    (r : Rows n (Fin d)) (hc : Covers r) {i k : Fin n} (hik : i≠k) (hr : ReversedPair hn r i k) :
    Function.Injective (fun j => r j (firstSlots j)) := by
  let g := fun z : Fin n × Fin n => r z.1 z.2
  have surj : Function.Surjective g := by
    intro v; obtain ⟨j,b,e⟩ := hc v; exact ⟨(j,b),e⟩
  have card : Fintype.card (Fin n × Fin n)≤Fintype.card (Fin d)+2 := by simpa [pow_two] using hd
  have sep (j : Fin n) : firstSlots j≠nextSlots hn := by
    intro e; have := congrArg Fin.val e; contradiction
  have ne : r k (nextSlots hn)≠r i (nextSlots hn) := by
    rw [←hr.1]
    exact (r i).injective.ne (sep i)
  have inj := two_deletions g surj card
    (u:=(k,nextSlots hn)) (v:=(i,firstSlots i)) (p:=(i,nextSlots hn)) (q:=(k,firstSlots k))
    (fun e => hik (congrArg Prod.fst e).symm) (fun e => hik (congrArg Prod.fst e)) hr.1.symm hr.2.symm ne
  let pack (j : Fin n) : {z : Fin n × Fin n // z≠(k,nextSlots hn) ∧ z≠(i,nextSlots hn)} :=
    ⟨(j,firstSlots j),fun e => sep j (congrArg Prod.snd e),fun e => sep j (congrArg Prod.snd e)⟩
  intro x y he
  exact congrArg (fun z => (Subtype.val z : Fin n × Fin n).1) (inj (a₁:=pack x) (a₂:=pack y) he)

theorem oriented_votes {n d : ℕ} (hn : 2≤n) (hd : n^2≤d+2)
    (r : Rows n (Fin d)) (hc : Covers r) (w : Fin d → Equiv.Perm (Fin n))
    {s t : Fin n → Fin n} (hs : Valid r w s) (ht : Valid r w t) {i : Fin n} (hi : s i<t i) :
    ∃ k, i≠k ∧ ReversedPair hn r i k ∧ VotesForSwitch r w i k := by
  obtain ⟨k,hki,si,ti,sk,tk,hx,hy⟩ := tight_switch hn hd r hc w hs ht hi
  have hk : s k<t k := by rw [sk,tk]; exact (by decide : 0<1)
  obtain ⟨j,hj,hvote⟩ := ht.2 i (s i) hi
  obtain ⟨j',hj',hvote'⟩ := ht.2 k (s k) hk
  have ej : j=k := ht.1 (hj.trans hx)
  have ej' : j'=i := ht.1 (hj'.trans hy)
  subst j; subst j'
  exact ⟨k,hki.symm,⟨by simpa only [si,tk] using hx,by simpa only [sk,ti] using hy⟩,
    ⟨by simpa only [si] using hvote,by simpa only [sk] using hvote'⟩⟩

theorem tight_nonunique_iff {n d : ℕ} (hn : 2≤n) (hd : n^2≤d+2)
    (r : Rows n (Fin d)) (hc : Covers r) (w : Fin d → Equiv.Perm (Fin n)) :
    1<slotCount r w ↔ ∃ i k, i≠k ∧ ReversedPair hn r i k ∧ VotesForSwitch r w i k := by
  constructor
  · intro h
    classical
    rw [slotCount,Nat.card_eq_fintype_card] at h
    obtain ⟨a,b,hab⟩ := Fintype.exists_pair_of_one_lt_card h
    have ne : a.val≠b.val := fun e => hab (Subtype.ext e)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rcases lt_or_gt_of_ne hi with z | z
    · obtain ⟨k,hk⟩ := oriented_votes hn hd r hc w a.property b.property z
      exact ⟨i,k,hk⟩
    · obtain ⟨k,hk⟩ := oriented_votes hn hd r hc w b.property a.property z
      exact ⟨i,k,hk⟩
  · rintro ⟨i,k,hik,hr,hw⟩
    exact switch_nonunique hn r w hik hr.1 hr.2 hw.1 hw.2
      (first_injective_of_tight_pair hn hd r hc hik hr)

#print axioms Arxiv.«1701.08900».RankPatterns.first_injective_of_tight_pair
#print axioms Arxiv.«1701.08900».RankPatterns.tight_nonunique_iff

end Arxiv.«1701.08900».RankPatterns
