import ArtinFinitePrimeProducts
import ArtinShiftedPrimeFactorTail
import ArtinOriginalCountVariance

/-! A finite bound on the difference between the truncated and full primitive-root rows. -/

set_option pp.fullNames true

open Finset
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

noncomputable def error (X d : ℕ) : ℝ :=
  |(progression X d:ℝ) - (X.primeCounting:ℝ)/d.totient|

theorem row_bound {K D X p : ℕ} (kpos : 0 < K) (dpos : 0 < D) (hp : p ∈ X.primesLE)
    (fourth : X < (D+1)^4) :
    truncation K.primesLE p - mean p ≤
      (if p ≤ K then 1 else 0) + (K:ℝ)⁻¹ + 4/(D:ℝ) +
        ∑ q ∈ (Ioc K D).filter Nat.Prime, if q ∣ p-1 then (q:ℝ)⁻¹ else 0 := by
  classical
  have prime := Nat.prime_of_mem_primesLE hp
  have pp := prime.two_le
  have bound := (truncate_mean prime K.primesLE (fun _ => Nat.prime_of_mem_primesLE)).2
  have self : (p:ℝ)⁻¹ ≤ (if p ≤ K then 1 else 0) + (K:ℝ)⁻¹ := by
    split_ifs with h
    · have le := inv_le_one_of_one_le₀ (show (1:ℝ)≤p by exact_mod_cast prime.one_le)
      linarith [show (0:ℝ)≤(K:ℝ)⁻¹ by positivity]
    · simp only [zero_add]
      exact inv_anti₀ (by exact_mod_cast kpos) (by exact_mod_cast (Nat.le_of_not_ge h))
  let S := (p-1).primeFactors \ K.primesLE
  have part := sum_filter_add_sum_filter_not S (fun q => q ≤ D) (fun q => (q:ℝ)⁻¹)
  have lower : S.filter (fun q => q ≤ D) =
      ((Ioc K D).filter Nat.Prime).filter (fun q => q ∣ p-1) := by
    ext q
    simp only [S,mem_filter,mem_sdiff,Nat.mem_primeFactors,Nat.mem_primesLE,mem_Ioc]
    have nz : p-1 ≠ 0 := by omega
    constructor
    · rintro ⟨⟨⟨pr,dv,_⟩,h⟩,qd⟩
      exact ⟨⟨⟨lt_of_not_ge (fun l => h ⟨l,pr⟩),qd⟩,pr⟩,dv⟩
    · rintro ⟨⟨⟨kq,qd⟩,pr⟩,dv⟩
      exact ⟨⟨⟨pr,dv,nz⟩,fun h => kq.not_ge h.1⟩,qd⟩
  have upper : S.filter (fun q => ¬ q ≤ D) ⊆ (p-1).primeFactors.filter (fun q => D < q) := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hq).1).1,Nat.lt_of_not_ge (mem_filter.mp hq).2⟩
  have rem := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q:ℝ)⁻¹) upper
    (by intros;positivity)).trans (large_reciprocals dpos (by omega)
      ((Nat.sub_le p 1).trans (Nat.le_of_mem_primesLE hp)) fourth)
  rw [lower,sum_filter] at part
  change _ ≤ (p:ℝ)⁻¹ + ∑ q ∈ S, (q:ℝ)⁻¹ at bound
  linarith

theorem medium_sum (X K D : ℕ) (kpos : 0 < K) :
    ∑ q ∈ (Ioc K D).filter Nat.Prime, (q:ℝ)⁻¹*progression X q ≤
      X.primeCounting*(K:ℝ)⁻¹ + ∑ q ∈ Icc 1 D, error X q := by
  classical
  let T := (Ioc K D).filter Nat.Prime
  have point (q) (hq : q ∈ T) : (q:ℝ)⁻¹*progression X q ≤
      X.primeCounting * (1/((q:ℝ)*(q-1))) + error X q := by
    have pr := (mem_filter.mp hq).2
    have e := le_abs_self ((progression X q:ℝ)-(X.primeCounting:ℝ)/q.totient)
    have eq : (q.totient:ℝ) = (q:ℝ)-1 := by rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le];simp
    have le : (q:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast pr.one_le)
    change _ ≤ error X q at e
    rw [eq] at e
    have scaled := mul_le_mul_of_nonneg_left e (show (0:ℝ)≤(q:ℝ)⁻¹ by positivity)
    have unit := mul_le_mul_of_nonneg_right le (abs_nonneg ((progression X q:ℝ)-(X.primeCounting:ℝ)/q.totient))
    change (q:ℝ)⁻¹*error X q ≤ 1*error X q at unit
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul] at scaled ⊢
    linarith only [scaled,unit]
  have s := sum_le_sum point
  rw [sum_add_distrib,←mul_sum] at s
  have mass : ∑ q ∈ T, 1/((q:ℝ)*(q-1)) ≤ (K:ℝ)⁻¹ := by
    apply le_trans _ (reciprocal_tail K D kpos)
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro q hq _
    have le : (1:ℝ)≤q := by exact_mod_cast (show 1≤q from kpos.trans_le (mem_Ioc.mp hq).1.le)
    positivity
  have sub : T ⊆ Icc 1 D := by
    intro q hq
    have h := mem_Ioc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨by omega,h.2⟩
  exact s.trans (add_le_add (mul_le_mul_of_nonneg_left mass (by positivity))
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)))

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.row_bound
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.medium_sum

end ArtinPrimitiveRootsConjecture.TranslatedVariance
