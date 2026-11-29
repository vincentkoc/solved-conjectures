import Green51WeightedSubbasis

/-! # A sparse subset covering every direction of a given minimum multiplicity -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularLayers Green51AffineMultiplicity
open scoped Classical Pointwise
namespace Green51SparseExtraction

theorem exponential_failure {n : ℕ} (A : Finset (Cube n)) (p : ℝ) (hp : p∈Set.Icc 0 1) (z : Cube n) :
    failure A (fun _ => p) z ≤ exp (-p^2*(representatives A z).card/2) := by
  by_cases nz : z=0
  · subst z
    rw [exact_zero,prod_const]
    simp only [representatives,zero_add,filter_mem_eq_inter,inter_self]
    have bound : (1-p)^A.card ≤ (exp (-p))^A.card :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp.2) (by linarith only [Real.add_one_le_exp (-p)]) _
    rw [←Real.exp_nat_mul] at bound
    apply bound.trans
    apply Real.exp_le_exp.mpr
    have order : p^2 ≤ 2*p := by nlinarith only [mul_nonneg hp.1 (sub_nonneg.mpr hp.2),hp.1]
    nlinarith only [mul_nonneg (show 0≤(A.card:ℝ) by positivity) (sub_nonneg.mpr order)]
  · rw [constant_nonzero A p z nz]
    have ev := paired A z nz
    obtain ⟨m,eq⟩ := ev
    have pair : (representatives A z).card=2*m := by omega
    rw [pair,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    have zero : 0 ≤ 1-p^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 1+p by linarith [hp.1])]
    have bound : (1-p^2)^m ≤ (exp (-p^2))^m :=
      pow_le_pow_left₀ zero (by linarith only [Real.add_one_le_exp (-p^2)]) _
    rw [←Real.exp_nat_mul] at bound
    refine bound.trans_eq (congrArg exp ?_)
    push_cast
    ring

theorem sparse_from_counts {n : ℕ} (A D : Finset (Cube n)) {s : ℝ} (hs : 0<s)
    (rich : ∀ z∈D,s ≤ (representatives A z).card) :
    ∃ C ⊆ A,D⊆C+C ∧ (C.card:ℝ) ≤ (A.card:ℝ)*sqrt (2*((n:ℝ)+1)/s)+1 := by
  classical
  let p := sqrt (2*((n:ℝ)+1)/s)
  have pos : 0 ≤ p := Real.sqrt_nonneg _
  have cover : D⊆A+A := by
    intro z hz
    apply (one_pair A z).mp
    exact_mod_cast hs.trans_le (rich z hz)
  by_cases large : 1≤p
  · refine ⟨A,Subset.rfl,cover,?_⟩
    change (A.card:ℝ) ≤ A.card*p+1
    nlinarith only [mul_nonneg (show 0 ≤ (A.card:ℝ) by positivity) (sub_nonneg.mpr large)]
  · have rp : p∈Set.Icc 0 1 := ⟨pos,(lt_of_not_ge large).le⟩
    obtain ⟨C,inA,dC,size⟩ := weighted_subbasis A D cover (fun _ => p) (fun _ _ => rp)
    have cost (z) (hz : z∈D) : failure A (fun _ => p) z ≤ ((2:ℝ)^n)⁻¹/2 := by
      have eq : p^2=2*((n:ℝ)+1)/s := Real.sq_sqrt (by positivity)
      have first : -p^2*(representatives A z).card/2 ≤ -((n:ℝ)+1) := by
        have mult := mul_le_mul_of_nonneg_left (rich z hz) (sq_nonneg p)
        have norm := (eq_div_iff hs.ne').mp eq
        linarith
      have growth : (2:ℝ)^(n+1) ≤ exp ((n:ℝ)+1) := by
        rw [show (n:ℝ)+1=((n+1:ℕ):ℝ)*1 by push_cast;ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)]) _
      have reciprocal := inv_anti₀ (show 0<(2:ℝ)^(n+1) by positivity) growth
      refine (exponential_failure A p rp z).trans ((Real.exp_le_exp.mpr first).trans ?_)
      rw [Real.exp_neg]
      exact reciprocal.trans_eq (by rw [pow_succ];ring)
    have mass := sum_le_sum cost
    have total : (D.card:ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast (show D.card≤2^n by simpa [Cube] using card_le_univ D)
    simp only [sum_const,nsmul_eq_mul] at size mass
    refine ⟨C,inA,dC,size.trans ?_⟩
    change A.card*p+2*∑ z∈D,failure A (fun _ => p) z ≤ A.card*p+1
    have big := mul_le_mul_of_nonneg_right total (show 0 ≤ ((2:ℝ)^n)⁻¹/2 by positivity)
    have h := mass.trans big
    rw [show (2:ℝ)^n*(((2:ℝ)^n)⁻¹/2)=1/2 by field_simp] at h
    linarith only [h]

end Green51SparseExtraction

#print axioms Green51SparseExtraction.exponential_failure
#print axioms Green51SparseExtraction.sparse_from_counts
