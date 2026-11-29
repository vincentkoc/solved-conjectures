import Mathlib

/-! The local factors for a pair of shifted primes have bounded harmonic mean. -/
namespace Arxiv.«2211.10788».RoughReturns
open Finset

noncomputable def cofactorWeight (K k : ℕ) : ℝ :=
  ∏ p ∈ K.primesLE, (1 + if p∣k then 8/(p:ℝ) else 0)

private theorem harmonic_multiples (K d : ℕ) (hd : 0<d) :
    (∑ k ∈ Icc 1 K, if d∣k then (k:ℝ)⁻¹ else 0) ≤ (d:ℝ)⁻¹*(harmonic K:ℝ) := by
  classical
  let S := (Icc 1 K).filter (d∣·)
  let f (k : ℕ) := k/d
  have fact (k : ℕ) (h : k ∈ S) : d*f k = k :=
    Nat.mul_div_cancel' (mem_filter.mp h).2
  have sub : S.image f ⊆ Icc 1 K := by
    intro i mem
    obtain ⟨k,h,rfl⟩ := mem_image.mp mem
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨by by_contra! zero;have := fact k h; simp [show f k=0 by omega] at this;omega,
      (Nat.div_le_self ..).trans hi⟩
  have inj : Set.InjOn f S := fun a ha b hb h => (fact a ha).symm.trans ((congrArg (d*·) h).trans (fact b hb))
  rw [←sum_filter]
  change (∑ k∈S,(k:ℝ)⁻¹) ≤ _
  calc
    _ = (d:ℝ)⁻¹ * ∑ i ∈ S.image f,(i:ℝ)⁻¹ := by
      rw [sum_image inj,mul_sum]
      apply sum_congr rfl;intro k h
      conv_lhs => rw [←fact k h,Nat.cast_mul,mul_inv_rev]
      ring
    _ ≤ _ := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum]
      simp only [Rat.cast_inv,Rat.cast_natCast]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)) (by positivity)

private theorem subset_weight {K : ℕ} {S : Finset ℕ} (hs : S⊆K.primesLE) (k : ℕ) :
    (∏ p∈S,if p∣k then 8/(p:ℝ) else 0) =
      (∏ p∈S,8/(p:ℝ))*(if (∏ p∈S,p)∣k then 1 else 0) := by
  classical
  by_cases h : ∀ p∈S,p∣k
  · have dv : (∏ p∈S,p)∣k := S.prod_primes_dvd k (fun p h => (Nat.prime_of_mem_primesLE (hs h)).prime) h
    rw [if_pos dv,mul_one]
    exact prod_congr rfl fun p mem => if_pos (h p mem)
  · push Not at h
    obtain ⟨p,mem,hp⟩ := h
    have nd : ¬(∏ p∈S,p)∣k := fun d => hp ((dvd_prod_of_mem _ mem).trans d)
    rw [if_neg nd,mul_zero]
    exact prod_eq_zero mem (if_neg hp)

noncomputable def averageConstant : ℝ := Real.exp (∑' n : ℕ, 8/((n:ℝ)^2))

theorem harmonic_weight_bound (K : ℕ) :
    (∑ k∈Icc 1 K, cofactorWeight K k*(k:ℝ)⁻¹) ≤ averageConstant*(1+Real.log K) := by
  classical
  let Q := K.primesLE
  let w (S : Finset ℕ) : ℝ := ∏ p∈S,8/(p:ℝ)
  let d (S : Finset ℕ) : ℕ := ∏ p∈S,p
  have hsum (S : Finset ℕ) (hs : S∈Q.powerset) :
      (∑ k ∈ Icc 1 K, (∏ p∈S, if p∣k then 8/(p:ℝ) else 0)*(k:ℝ)⁻¹) ≤
      (∏ p∈S,8/((p:ℝ)^2))*(harmonic K:ℝ) := by
    have sub := mem_powerset.mp hs
    have positive : 0<d S := prod_pos fun p h => (Nat.prime_of_mem_primesLE (sub h)).pos
    calc
      _ = w S * (∑ k∈Icc 1 K,if d S∣k then (k:ℝ)⁻¹ else 0) := by
        rw [mul_sum];apply sum_congr rfl;intro k _
        rw [subset_weight sub]
        by_cases h : d S∣k <;> simp [w,d] at h ⊢
      _ ≤ w S*((d S:ℝ)⁻¹*(harmonic K:ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_multiples K (d S) positive) (prod_nonneg (by intros;positivity))
      _ = _ := by
        rw [←mul_assoc];congr 1
        simp only [w,d,Nat.cast_prod,←prod_inv_distrib,←prod_mul_distrib]
        apply prod_congr rfl;intro p _;ring
  have summable : Summable (fun n : ℕ => 8/(n:ℝ)^2) := by
    simpa only [div_eq_mul_inv] using
      (Real.summable_nat_pow_inv.mpr (by decide : 1<2)).mul_left (8:ℝ)
  have product : (∏ p∈Q,(1+8/(p:ℝ)^2)) ≤ averageConstant :=
    (Real.prod_one_add_le_exp_sum Q (by intro i;positivity)).trans (Real.exp_le_exp.mpr
      (summable.sum_le_tsum Q (by intros;positivity)))
  calc
    _ = ∑ S∈Q.powerset, ∑ k∈Icc 1 K,(∏ p∈S, if p∣k then 8/(p:ℝ) else 0)*(k:ℝ)⁻¹ := by
      simp only [cofactorWeight,prod_one_add,sum_mul,Q]
      rw [sum_comm]
    _ ≤ ∑ S∈Q.powerset,(∏ p∈S,8/((p:ℝ)^2))*(harmonic K:ℝ) := sum_le_sum hsum
    _ = (∏ p∈Q,(1+8/((p:ℝ)^2)))*(harmonic K:ℝ) := by rw [←sum_mul,prod_one_add]
    _ ≤ _ := mul_le_mul product (harmonic_le_one_add_log K) (by rw [harmonic_eq_sum_Icc,Rat.cast_sum]; apply sum_nonneg; intros; simp only [Rat.cast_inv,Rat.cast_natCast];positivity) (Real.exp_pos _).le

#print axioms harmonic_weight_bound
end Arxiv.«2211.10788».RoughReturns
