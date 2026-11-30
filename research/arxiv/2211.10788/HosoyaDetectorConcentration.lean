import HosoyaDetectorVariance

/-! Finite exceptional counts for the proportion of Pell-obstructing primes. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset Real
open scoped Classical
noncomputable section

def outliers (Q X A : ℕ) (ε : ℝ) := (range X).filter fun n =>
  ε*(tests Q).card ≤ |(hits Q (A+n):ℝ)-(tests Q).card/4|

theorem mean_bias {Q : ℕ} (large : 44 ≤ Q) :
    |meanHits Q-(tests Q).card/4| ≤ (tests Q).card*(7/(4*(Q:ℝ))) := by
  let μ (i : tests Q) : ℝ :=
    letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primesLE (mem_filter.mp i.property).1⟩
    localMean i.val
  have point (i : tests Q) : |μ i-1/4| ≤ 7/(4*(Q:ℝ)) := by
    let : Fact i.val.Prime := ⟨Nat.prime_of_mem_primesLE (mem_filter.mp i.property).1⟩
    obtain ⟨_,lt,res⟩ := mem_filter.mp i.property
    apply (local_bias (large.trans_lt lt) res).trans
    gcongr
  have id : meanHits Q-(tests Q).card/4=∑ i, (μ i-1/4) := by
    rw [sum_sub_distrib]
    simp [meanHits,μ];ring
  rw [id]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : tests Q, 7/(4*(Q:ℝ)) := sum_le_sum (fun i _ => point i)
    _ = _ := by simp

theorem exceptional_count {Q : ℕ} (large : 44 ≤ Q) (X A : ℕ)
    {ε : ℝ} (pos : 0<ε) (precision : 7/(4*(Q:ℝ)) ≤ ε/2) :
    (outliers Q X A ε).card*ε^2*(tests Q).card ≤
      2*((X:ℝ)+2*((2*Q)^2:ℕ)*harmonic ((2*Q)^2)) := by
  let K : ℝ := (tests Q).card
  let C := 2*((X:ℝ)+2*((2*Q)^2:ℕ)*harmonic ((2*Q)^2))
  have kn : 0≤K := Nat.cast_nonneg _
  have bias : |meanHits Q-K/4| ≤ K*(ε/2) :=
    (mean_bias large).trans (mul_le_mul_of_nonneg_left precision kn)
  have harm : 0 ≤ (harmonic ((2*Q)^2):ℝ) := by
    have h : 0 ≤ harmonic ((2*Q)^2) := Finset.sum_nonneg (by intros; positivity)
    exact_mod_cast h
  by_cases zero : K=0
  · change _*_*K ≤ C
    rw [zero,mul_zero]
    dsimp [C]; positivity
  have kp := lt_of_le_of_ne kn (Ne.symm zero)
  have term (n : ℕ) (bad : n ∈ outliers Q X A ε) :
      (ε*K/2)^2 ≤ ((hits Q (A+n):ℝ)-meanHits Q)^2 := by
    have lo : ε*K ≤ |(hits Q (A+n):ℝ)-K/4| := (mem_filter.mp bad).2
    have tri := abs_sub_le (hits Q (A+n):ℝ) (meanHits Q) (K/4)
    have rhs : ε*K/2 ≤ |(hits Q (A+n):ℝ)-meanHits Q| := by linarith
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0≤ε*K/2) rhs 2
  have cap : (outliers Q X A ε).card*(ε*K/2)^2 ≤ C*K/4 := calc
    _ = ∑ _n ∈ outliers Q X A ε, (ε*K/2)^2 := by simp
    _ ≤ _ := sum_le_sum term
    _ ≤ ∑ n ∈ range X, ((hits Q (A+n):ℝ)-meanHits Q)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
    _ ≤ _ := hits_variance Q X A
  change _*_*K ≤ C
  apply le_of_mul_le_mul_right (a:=K) _ kp
  nlinarith only [cap]

#print axioms mean_bias
#print axioms exceptional_count
end
end Arxiv.«2211.10788».HosoyaDetectorSieve
