import Green51PrimeCardinalityColumns

/-! # A finite prime-counting estimate for all exceptional row sizes -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Finset
open scoped Classical

def primeMain (X : ℕ) := small.biUnion fun s => (X/s).primesLE.image (s*·)

def secondary (X : ℕ) :=
  let P := (40*X).sqrt.primesLE
  (small ×ˢ (P ×ˢ P)).image (fun a => a.1*a.2.1*a.2.2)

theorem main_count (X : ℕ) : (primeMain X).card≤∑ s∈small, (X/s).primeCounting := by
  apply le_trans card_biUnion_le
  apply sum_le_sum
  intro s _
  simpa only [Nat.primesLE_card_eq_primeCounting] using
    (card_image_le (s:=(X/s).primesLE) (f:=(s*·)))

theorem secondary_count (X : ℕ) :
    (secondary X).card≤7*(40*X).sqrt.primeCounting^2 := by
  unfold secondary
  apply le_trans card_image_le
  simp [card_product,card_small,Nat.primesLE_card_eq_primeCounting,pow_two]

theorem classified_population (X : ℕ) : exceptionSet X ⊆ (primeMain X ∪ Icc 1 cutoff) ∪ secondary X := by
  intro k hk
  obtain ⟨ran,exc⟩ := mem_filter.mp hk
  obtain ⟨pos,top⟩ := mem_Icc.mp ran
  by_cases big : cutoff<k
  · rcases large_exception big exc with ⟨s,hs,p,pp,eq⟩|⟨s,hs,p,q,pp,qp,ord,bound,eq⟩
    · apply mem_union_left; apply mem_union_left
      exact mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨p,Nat.mem_primesLE.mpr
        ⟨(Nat.le_div_iff_mul_le (small_range hs).1).mpr (by simpa [eq,mul_comm] using top),pp⟩,eq.symm⟩⟩
    · apply mem_union_right
      have lim : q≤(40*X).sqrt := Nat.le_sqrt.mpr (by nlinarith)
      exact mem_image.mpr ⟨(s,p,q),mem_product.mpr ⟨hs,mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨ord.trans lim,pp⟩,Nat.mem_primesLE.mpr ⟨lim,qp⟩⟩⟩,eq.symm⟩
  · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨pos,by omega⟩))

theorem finite_counts (X : ℕ) :
    (∑ s∈small, (X/s).primeCounting)≤(exceptionSet X).card+63 ∧
    (exceptionSet X).card≤(∑ s∈small, (X/s).primeCounting)+cutoff+7*(40*X).sqrt.primeCounting^2 := by
  refine ⟨main_lower X,?_⟩
  have inc := classified_population X
  have count := card_le_card inc
  have u := card_union_le (primeMain X∪Icc 1 cutoff) (secondary X)
  have v := card_union_le (primeMain X) (Icc 1 cutoff)
  simp only [Nat.card_Icc] at v
  have up := main_count X
  have rem := secondary_count X
  omega

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.primeMain
#print axioms Green51RootSizeSieve.secondary
#print axioms Green51RootSizeSieve.main_count
#print axioms Green51RootSizeSieve.secondary_count
#print axioms Green51RootSizeSieve.classified_population
#print axioms Green51RootSizeSieve.finite_counts
