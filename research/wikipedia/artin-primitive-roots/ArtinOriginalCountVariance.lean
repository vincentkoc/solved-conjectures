import ArtinPrimitiveResidueMoments
import ArtinTranslatedPeriodicSieve

/-! A uniform variance bound on the original primitive-root prime counts in any translated interval. -/

set_option pp.fullNames true

open Finset
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

noncomputable def count (Y : ℕ) (a : ℤ) : ℕ := by
  classical
  exact ((Nat.primesLE Y).filter (fun p => p ∈ S a)).card

noncomputable def totalMean (Y : ℕ) : ℝ := ∑ p ∈ Nat.primesLE Y, mean p

noncomputable def totalVariance (Y : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE Y, mean p*(1-mean p)

theorem original_variance (A : ℤ) (H Y : ℕ) :
    (∑ n ∈ range H, ((count Y (A+n):ℝ)-totalMean Y)^2) ≤
      2*((H:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2))*totalVariance Y := by
  classical
  let P := Nat.primesLE Y
  let q (i : P) : ℕ := i.val
  let _ (i : P) : Fact (q i).Prime := ⟨Nat.prime_of_mem_primesLE i.prop⟩
  have cop : Pairwise (fun i j : P => (q i).Coprime (q j)) := by
    intro i j ne
    apply (Nat.coprime_primes (Fact.out : (q i).Prime) (Fact.out : (q j).Prime)).mpr
    exact fun e => ne (Subtype.ext e)
  have res := translated_sampling q cop (fun i => centered (q i)) (fun i => mean (q i)*(1-mean (q i)))
    (fun i => (local_moments (q i)).1)
    (fun i => by simpa only [mul_assoc] using (local_moments (q i)).2)
    Y H (fun i => Nat.le_of_mem_primesLE i.prop) A
  have val (n : ℕ) : (∑ i : P, centered (q i) ((A : ZMod (q i))+n)) =
      (count Y (A+n):ℝ)-totalMean Y := by
    simp only [centered,sum_sub_distrib]
    have ind (i : P) : ((A : ZMod (q i))+n) ∈ residues (q i) ↔ q i ∈ S (A+n) := by
      simpa using (mem_residues (p:=q i) (A+n))
    simp_rw [ind]
    dsimp only [q]
    rw [Finset.sum_coe_sort P (fun p => if p ∈ S (A+n) then (1:ℝ) else 0),
      Finset.sum_coe_sort P mean,← sum_filter]
    simp [count,totalMean,P]
  simpa only [val,q,totalVariance,Finset.sum_coe_sort P (fun p => mean p*(1-mean p))] using res

theorem variance_le (Y : ℕ) : totalVariance Y ≤ (Y.primeCounting:ℝ)/4 := by
  classical
  calc
    totalVariance Y ≤ ∑ _p ∈ Nat.primesLE Y, (1/4:ℝ) := by
      apply sum_le_sum
      intro p _
      nlinarith only [sq_nonneg (mean p-1/2)]
    _ = _ := by simp [Nat.primesLE_card_eq_primeCounting,div_eq_mul_inv]

theorem original_exceptions (A : ℤ) (H Y : ℕ) (E : ℝ) (ep : 0 ≤ E) :
    (((range H).filter (fun n : ℕ => E ≤ |(count Y (A+(n:ℤ)):ℝ)-totalMean Y|)).card:ℝ)*E^2 ≤
      ((H:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2))*Y.primeCounting/2 := by
  classical
  let T : Finset ℕ := (range H).filter (fun n : ℕ => E ≤ |(count Y (A+(n:ℤ)):ℝ)-totalMean Y|)
  have del : (T.card:ℝ)*E^2 ≤ ∑ n ∈ range H, ((count Y (A+n):ℝ)-totalMean Y)^2 := by
    calc
      _ = ∑ _n ∈ T, E^2 := by simp
      _ ≤ ∑ n ∈ T, ((count Y (A+n):ℝ)-totalMean Y)^2 := by
        apply sum_le_sum
        intro n hn
        simpa only [sq_abs] using pow_le_pow_left₀ ep (mem_filter.mp hn).2 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)
  have hpos : 0 ≤ (harmonic (Y^2):ℝ) := by
    have h : 0 ≤ harmonic (Y^2) := sum_nonneg (by intros; positivity)
    exact_mod_cast h
  have final := mul_le_mul_of_nonneg_left (variance_le Y)
    (show 0 ≤ 2*((H:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2)) by positivity)
  calc
    _ ≤ _ := del
    _ ≤ _ := original_variance A H Y
    _ ≤ _ := by linarith only [final]

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.original_variance
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.variance_le
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.original_exceptions

end ArtinPrimitiveRootsConjecture.TranslatedVariance
