import Green51ComparableSemiprimeSizes

/-! # Counting comparable semiprime exceptions outside the seven prime columns -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Finset
open scoped Classical

noncomputable def residualExceptions (X : ℕ) := exceptionSet X \ primeMain X

def primeInterval (L U : ℕ) := U.primesLE \ L.primesLE

theorem primeInterval_card (L U : ℕ) (h : L≤U) :
    (primeInterval L U).card=U.primeCounting-L.primeCounting := by
  unfold primeInterval
  rw [card_sdiff_of_subset, Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩

theorem residual_upper (X : ℕ) :
    (residualExceptions X).card≤cutoff+7*(40*X).sqrt.primeCounting^2 := by
  have inc : residualExceptions X ⊆ Icc 1 cutoff ∪ secondary X := by
    intro k hk
    obtain ⟨hit,no⟩ := mem_sdiff.mp hk
    rcases mem_union.mp (classified_population X hit) with l|r
    · exact mem_union_left _ ((mem_union.mp l).resolve_left no)
    · exact mem_union_right _ r
  have h := (card_le_card inc).trans (card_union_le ..)
  rw [Nat.card_Icc] at h
  have bound := secondary_count X
  omega

theorem residual_lower {X Y : ℕ} (floor : Y^2≤X) (big : 30≤Y) :
    (Y/2).primeCounting.sub (Y/3).primeCounting * (Y.primeCounting-(Y/2).primeCounting) ≤
      (residualExceptions X).card := by
  let L := primeInterval (Y/3) (Y/2)
  let R := primeInterval (Y/2) Y
  have range {p a b : ℕ} (hp : p∈primeInterval a b) : p.Prime ∧ a<p ∧ p≤b := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hp
    obtain ⟨ub,pp⟩ := Nat.mem_primesLE.mp h
    exact ⟨pp,lt_of_not_ge (fun bad => no (Nat.mem_primesLE.mpr ⟨bad,pp⟩)),ub⟩
  have size : (L ×ˢ R).card≤(residualExceptions X).card := by
    apply card_le_card_of_injOn (fun z : ℕ×ℕ => z.1*z.2)
    · rintro ⟨p,q⟩ hz
      obtain ⟨lr,rr⟩ := mem_product.mp hz
      obtain ⟨pp,pl,ph⟩ := range (show p∈primeInterval (Y/3) (Y/2) from lr)
      obtain ⟨qp,ql,qh⟩ := range (show q∈primeInterval (Y/2) Y from rr)
      have ord : p≤q := by omega
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pp.pos qp.pos,?_⟩,
        comparable_exception pp qp ord (by omega)⟩,outside_columns pp qp (by omega) ord⟩
      exact (Nat.mul_le_mul (show p≤Y by omega) qh).trans (by simpa [pow_two] using floor)
    · rintro ⟨p,q⟩ ha ⟨p',q'⟩ hb eq
      obtain ⟨hp,hq⟩ := mem_product.mp ha
      obtain ⟨hp',hq'⟩ := mem_product.mp hb
      obtain ⟨pp,_,ph⟩ := range (show p∈primeInterval (Y/3) (Y/2) from hp)
      obtain ⟨qp,ql,_⟩ := range (show q∈primeInterval (Y/2) Y from hq)
      obtain ⟨pu,_,ph'⟩ := range (show p'∈primeInterval (Y/3) (Y/2) from hp')
      obtain ⟨qu,ql',_⟩ := range (show q'∈primeInterval (Y/2) Y from hq')
      rcases prime_factor_pair pu qu pp.one_lt qp.one_lt eq with ⟨a,b⟩|⟨a,_⟩
      · exact Prod.ext a b
      · omega
  simpa [card_product,L,R,primeInterval_card _ _ (show Y/3≤Y/2 by omega),
    primeInterval_card _ _ (show Y/2≤Y by omega)] using size

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.residualExceptions
#print axioms Green51RootSizeSieve.primeInterval
#print axioms Green51RootSizeSieve.primeInterval_card
#print axioms Green51RootSizeSieve.residual_upper
#print axioms Green51RootSizeSieve.residual_lower
