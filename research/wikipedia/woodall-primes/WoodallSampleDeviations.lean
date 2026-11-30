import WoodallCutoffMass

/-! # Truncated prime-factor counts of Woodall numbers on translated progressions -/

open Finset Real
namespace WoodallPrimes.ResidueDistribution

def smallCount (Y n : ℕ) := (Y.primesLE.filter (· ∣ woodall n)).card

theorem score_eq_card (S : Finset ℕ) (x : ℕ) :
    score S x = ((S.filter (· ∣ woodall x)).card:ℝ) := by
  simp [score,mark]

theorem truncation_error {D : ℕ} (hD : 0 < D) (Y n : ℕ) :
    |(smallCount Y n:ℝ)-score (eligible D Y) n| ≤ ((2*D).primeFactors.card:ℝ) := by
  let S := Y.primesLE.filter (· ∣ woodall n)
  let E := (eligible D Y).filter (· ∣ woodall n)
  have hES : E ⊆ S := fun p hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hdiff : S \ E ⊆ (2*D).primeFactors := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact removing_stride hD Y (mem_sdiff.mpr ⟨(mem_filter.mp hp).1,
      fun he => hn (mem_filter.mpr ⟨he,(mem_filter.mp hp).2⟩)⟩)
  rw [score_eq_card]
  change |(S.card:ℝ)-(E.card:ℝ)| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast card_le_card hES))]
  have h := card_le_card hdiff
  rw [card_sdiff_of_subset hES] at h
  have h' := card_le_card hES
  exact sub_le_iff_le_add.mpr (by exact_mod_cast (show S.card ≤ (2*D).primeFactors.card + E.card by omega))

theorem sample_variance {D A N : ℕ} (hA : 0 < A) (hN : 1 ≤ N) :
    let S := eligible D (WieferichPrime.BaseDensity.cut N)
    (∑ i ∈ range N,(score S (D*i+A)-mass S)^2) ≤ N*(mass S+5) := by
  intro S
  have pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hc : ∀ p ∈ S, (2*D).Coprime p := fun p hp => (mem_filter.mp hp).2
  have hsq : (cost S)^2 ≤ N := cutoff_cost D N
  have cn : cost S ≤ N := by
    by_cases hl : cost S ≤ 1
    · exact hl.trans (by exact_mod_cast hN)
    · nlinarith only [hsq,mul_nonneg (by linarith : 0 ≤ cost S) (sub_nonneg.mpr (le_of_not_ge hl))]
  linarith only [score_variance hA N S pr hc,hsq,cn]

noncomputable def exceptions (D A N : ℕ) (ε : ℝ) := (range N).filter fun i =>
  ε ≤ |(smallCount (WieferichPrime.BaseDensity.cut N) (D*i+A):ℝ)/log (log N)-1|

theorem exception_bound {D A N : ℕ} (hD : 0 < D) (hA : 0 < A) (hN : 16 ≤ N)
    {ε : ℝ} (hε : 0 < ε) (hsize : meanError D+5 ≤ log (log N))
    (hscale : 2*(meanError D+((2*D).primeFactors.card:ℝ)) ≤ ε*log (log N)) :
    ((exceptions D A N ε).card:ℝ)/N ≤ (8/ε^2)/log (log N) := by
  let L := log (log (N:ℝ))
  let Y := WieferichPrime.BaseDensity.cut N
  let S := eligible D Y
  let B := exceptions D A N ε
  have hm : |mass S-L| ≤ meanError D := cutoff_mass hD hN
  change meanError D+5 ≤ L at hsize
  change 2*(meanError D+_) ≤ ε*L at hscale
  have h0 := (abs_nonneg _).trans hm
  have pos : 0 < L := by linarith
  have npos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdeviates (i : ℕ) (hi : i ∈ B) : ε*L/2 ≤ |score S (D*i+A)-mass S| := by
    have h := (mem_filter.mp hi).2
    change ε ≤ |(smallCount Y (D*i+A):ℝ)/L-1| at h
    rw [div_sub_one pos.ne',abs_div,abs_of_pos pos,le_div_iff₀ pos] at h
    have ht : |(smallCount Y (D*i+A):ℝ)-score S (D*i+A)| ≤ _ := truncation_error hD Y _
    linarith only [h,ht,hm,hscale,abs_sub_le (smallCount Y (D*i+A):ℝ) (score S (D*i+A)) L,
      abs_sub_le (score S (D*i+A)) (mass S) L]
  have b : (B.card:ℝ)*(ε*L/2)^2 ≤ (N:ℝ)*(2*L) := calc
    _ = ∑ _i ∈ B, (ε*L/2)^2 := by simp
    _ ≤ ∑ i ∈ B, (score S (D*i+A)-mass S)^2 := by
      apply sum_le_sum
      intro i hi
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (hdeviates i hi) 2
    _ ≤ ∑ i ∈ range N, (score S (D*i+A)-mass S)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ N*(mass S+5) := sample_variance hA (by omega)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hm).2]) npos.le
  change (B.card:ℝ)/N ≤ (8/ε^2)/L
  rw [div_le_div_iff₀ npos pos,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hε)]
  apply le_of_mul_le_mul_right (a:=L) _ pos
  nlinarith only [b]

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.score_eq_card
#print axioms WoodallPrimes.ResidueDistribution.truncation_error
#print axioms WoodallPrimes.ResidueDistribution.sample_variance
#print axioms WoodallPrimes.ResidueDistribution.exception_bound
