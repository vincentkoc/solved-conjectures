import Green51SmallSemiprimeColumns

/-! # An upper count for the remaining failures using comparable prime factors -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Finset Green51OrdinaryPrimeSpectra Green51PrimeTupleSpectra Green51FullDivisorSpectra
open Green51RootSizeSieve
open scoped Classical

theorem pair_of_two {k : ℕ} (sf : Squarefree k) (count : k.primeFactors.card=2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ p*q=k := by
  obtain ⟨a,q,eq,_,qp,af,ac,maximal⟩ := largest_fragment (r:=1) sf count
  obtain ⟨p,hp⟩ := card_eq_one.mp ac
  have inside : p∈a.primeFactors := hp ▸ mem_singleton_self _
  have pp := (Nat.mem_primeFactors.mp inside).1
  have sz := Nat.prod_primeFactors_of_squarefree af
  rw [hp,prod_singleton] at sz
  exact ⟨p,q,pp,qp,maximal p inside,sz ▸ eq⟩

theorem small_prime {p : ℕ} (hp : p.Prime) (small : p≤9) : p∈forbiddenPrimes := by
  interval_cases p <;> norm_num [forbiddenPrimes] at *

theorem alternatives {k X : ℕ} (h : k∈failed 2 X) :
    k∈columns X ∨ k≤81 ∨
      ∃ p q : ℕ, p∈(128*X).sqrt.primesLE ∧ q∈(128*X).sqrt.primesLE ∧ p*q=k := by
  obtain ⟨mem,sf,ct,bad⟩ := mem_filter.mp h
  have kx := Nat.le_of_lt_succ (mem_range.mp mem)
  obtain ⟨p,q,pp,qp,ord,rfl⟩ := pair_of_two sf ct
  by_cases qhi : 9<q
  · by_cases small : p≤9
    · apply Or.inl
      apply mem_biUnion.mpr
      refine ⟨p,small_prime pp small,mem_image.mpr ⟨q,mem_filter.mpr ⟨?_,qhi⟩,rfl⟩⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le pp.pos).mpr (mul_comm p q ▸ kx),qp⟩
    · have qlo : q < 128*p := by
        by_contra! hi
        apply bad
        exact stratum_step (stratum_prime pp (by omega)) qp (by norm_num; omega)
      have bound : q≤(128*X).sqrt := by
        apply Nat.le_sqrt.mpr
        have mul := Nat.mul_le_mul_right q qlo.le
        nlinarith only [mul,Nat.mul_le_mul_left 128 kx]
      exact Or.inr (Or.inr ⟨p,q,Nat.mem_primesLE.mpr ⟨ord.le.trans bound,pp⟩,
        Nat.mem_primesLE.mpr ⟨bound,qp⟩,rfl⟩)
  · exact Or.inr (Or.inl (Nat.mul_le_mul (by omega : p≤9) (by omega : q≤9)))

noncomputable def remainder (X : ℕ) := failed 2 X \ columns X

theorem finite_remainder (X : ℕ) :
    (remainder X).card ≤ 82+(128*X).sqrt.primeCounting^2 := by
  let P := (128*X).sqrt.primesLE
  have sub : remainder X ⊆ range 82 ∪ (P ×ˢ P).image (fun z => z.1*z.2) := by
    intro k h
    obtain ⟨hit,out⟩ := mem_sdiff.mp h
    rcases (alternatives hit).resolve_left out with small | ⟨p,q,pp,qp,eq⟩
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨pp,qp⟩,eq⟩)
  have cap := (card_le_card sub).trans (card_union_le ..)
  have extra := card_image_le (s:=P ×ˢ P) (f:=fun z : ℕ×ℕ => z.1*z.2)
  rw [card_product] at extra
  simpa [P,Nat.primesLE_card_eq_primeCounting,pow_two] using
    cap.trans (Nat.add_le_add_left extra _)

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.pair_of_two
#print axioms Green51SemiprimeReadouts.small_prime
#print axioms Green51SemiprimeReadouts.alternatives
#print axioms Green51SemiprimeReadouts.remainder
#print axioms Green51SemiprimeReadouts.finite_remainder
