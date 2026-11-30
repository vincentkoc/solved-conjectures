import AliquotConsecutiveMaxima

/-! Packing long gaps between consecutive primes into the original index interval. -/
namespace UntouchableNumber.InverseEdge

open Finset

private theorem later_prime (p : ℕ) : ∃ q : ℕ, q.Prime ∧ p < q := by
  obtain ⟨q,big,prime⟩ := Nat.exists_infinite_primes (p+1)
  exact ⟨q,prime,by omega⟩

noncomputable def following (p : ℕ) := Nat.find (later_prime p)

theorem following_spec (p : ℕ) : (following p).Prime ∧ p < following p :=
  Nat.find_spec (later_prime p)

theorem following_min {p q : ℕ} (hq : q.Prime) (h : p < q) : following p ≤ q :=
  Nat.find_min' (later_prime p) ⟨hq,h⟩

theorem following_mono : Monotone following := by
  intro p r le
  have h := following_spec r
  exact following_min h.1 (le.trans_lt h.2)

noncomputable def shortStarts (P : Finset ℕ) (N H : ℕ) : Finset ℕ :=
  (P.filter fun p => following p ≤ 2*N).filter fun p => following p ≤ p+H

theorem gap_packing (P : Finset ℕ) {N H : ℕ}
    (inside : ∀ p ∈ P, N < p ∧ p ≤ 2*N ∧ p.Prime) :
    ∃ b : ℕ, P.card ≤ (shortStarts P N H).card+b+1 ∧ b*H ≤ N := by
  classical
  let S := P.filter fun p => following p ≤ 2*N
  let tail := P.filter fun p => ¬ following p ≤ 2*N
  let bad := S.filter fun p => ¬ following p ≤ p+H
  have tail_small : tail.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨pm,pend⟩ := mem_filter.mp hp
    obtain ⟨qm,qend⟩ := mem_filter.mp hq
    rcases lt_trichotomy p q with h|h|h
    · exact (pend ((following_min (inside q qm).2.2 h).trans (inside q qm).2.1)).elim
    · exact h
    · exact (qend ((following_min (inside p pm).2.2 h).trans (inside p pm).2.1)).elim
  have splitP : S.card+tail.card=P.card := card_filter_add_card_filter_not _
  have splitS : (shortStarts P N H).card+bad.card=S.card := card_filter_add_card_filter_not _
  refine ⟨bad.card,by omega,?_⟩
  let cells := bad ×ˢ range H
  let place (z : ℕ × ℕ) := z.1+z.2+1
  have cell {p i : ℕ} (h : (p,i) ∈ cells) :
      N < p ∧ p.Prime ∧ p+i+1 < following p ∧ following p ≤ 2*N := by
    obtain ⟨pb,ih⟩ := mem_product.mp h
    obtain ⟨ps,long⟩ := mem_filter.mp pb
    obtain ⟨pp,bound⟩ := mem_filter.mp ps
    change ¬ following p ≤ p+H at long
    have lim := mem_range.mp ih
    exact ⟨(inside p pp).1,(inside p pp).2.2,by omega,bound⟩
  have count : cells.card ≤ (Ioc N (2*N)).card := by
    apply card_le_card_of_injOn place
    · rintro ⟨p,i⟩ hz
      obtain ⟨pn,_,hi,cap⟩ := cell hz
      exact mem_Ioc.mpr ⟨by dsimp [place]; omega,by dsimp [place]; omega⟩
    · rintro ⟨p,i⟩ hp ⟨q,j⟩ hq eq
      change p+i+1=q+j+1 at eq
      obtain ⟨_,pp,ipl,_⟩ := cell hp
      obtain ⟨_,qp,jpl,_⟩ := cell hq
      rcases lt_trichotomy p q with h|h|h
      · have := following_min qp h
        omega
      · exact Prod.ext h (by dsimp; omega)
      · have := following_min pp h
        omega
  simpa [cells,card_product,Nat.card_Ioc,show 2*N-N=N by omega] using count

#print axioms UntouchableNumber.InverseEdge.gap_packing

end UntouchableNumber.InverseEdge
