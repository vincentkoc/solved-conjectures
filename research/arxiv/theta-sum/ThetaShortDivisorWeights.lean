import ThetaShortDivisorEuler

/-! A Rankin bound that depends on the size of the integer through its logarithm. -/
namespace Arxiv.«2501.03234».ThetaShortDivisorWeights
open Finset Real ThetaShortDivisorEuler
noncomputable section

theorem prime_count {n : ℕ} (hn : 0<n) :
    (n.primeFactors.card:ℝ)*log 2≤log (n:ℝ) := by
  have H : 2^n.primeFactors.card≤n := by
    apply le_trans _ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    calc
      _ = ∏ _p∈n.primeFactors,2 := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have he : (2:ℝ)^n.primeFactors.card≤(n:ℝ) := by exact_mod_cast H
  have h := log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) he
  simpa only [log_pow] using h

theorem prime_weight {n Y : ℕ} (hY : 0<Y) {σ : ℝ} (hs : 0<σ) (hs' : σ≤1) :
    (∑ p∈n.primeFactors,(p:ℝ)^(-σ))≤(Y:ℝ)^(1-σ)*(harmonic Y:ℝ)+n.primeFactors.card*(Y:ℝ)^(-σ) := by
  let A := n.primeFactors.filter (·≤Y)
  let B := n.primeFactors.filter (fun p => ¬p≤Y)
  have hy : (0:ℝ)<Y := by exact_mod_cast hY
  have ha : A⊆Icc 1 Y := by
    intro p h
    obtain ⟨hp,hy⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,hy⟩
  have hsmall : (∑ p∈A,(p:ℝ)^(-σ))≤(Y:ℝ)^(1-σ)*(harmonic Y:ℝ) := by
    calc
      _ ≤ ∑ p∈A,(Y:ℝ)^(1-σ)*(p:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have h := mem_Icc.mp (ha hp)
        have hpos : (0:ℝ)<p := by exact_mod_cast h.1
        have he : (p:ℝ)^(-σ)=(p:ℝ)^(1-σ)*(p:ℝ)⁻¹ := by
          rw [←Real.rpow_neg_one,←Real.rpow_add hpos];ring_nf
        rw [he]
        gcongr;linarith
      _ = (Y:ℝ)^(1-σ)*∑ p∈A,(p:ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg ha (by intros;positivity)
  have hlarge : (∑ p∈B,(p:ℝ)^(-σ))≤n.primeFactors.card*(Y:ℝ)^(-σ) := by
    calc
      _ ≤ ∑ _p∈B,(Y:ℝ)^(-σ) := by
        apply sum_le_sum
        intro p hp
        have h : Y≤p := (lt_of_not_ge (mem_filter.mp hp).2).le
        exact rpow_le_rpow_of_nonpos hy (by exact_mod_cast h) (by linarith)
      _ = (B.card:ℝ)*(Y:ℝ)^(-σ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset ..)) (by positivity)
  rw [←sum_filter_add_sum_filter_not n.primeFactors (·≤Y)]
  exact add_le_add hsmall hlarge

theorem scaled {n Y : ℕ} (hn : 0<n) (hY : 0<Y) {σ B : ℝ} (hs : 0<σ) (hs' : σ≤1)
    (hb : log (n:ℝ)≤B*Y) :
    (∑ p∈n.primeFactors,(p:ℝ)^(-σ))≤(Y:ℝ)^(1-σ)*(1+log Y+B/log 2) := by
  have h₂ : 0<log 2 := log_pos (by norm_num)
  have hy : (0:ℝ)<Y := by exact_mod_cast hY
  have hc : (n.primeFactors.card:ℝ)≤(B/log 2)*Y := by
    rw [div_mul_eq_mul_div,(le_div_iff₀ h₂)]
    exact (prime_count hn).trans hb
  apply (prime_weight hY hs hs').trans
  have hh := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log Y) (rpow_nonneg hy.le (1-σ))
  have ht := mul_le_mul_of_nonneg_right hc (rpow_nonneg hy.le (-σ))
  have he : (Y:ℝ)*(Y:ℝ)^(-σ)=(Y:ℝ)^(1-σ) := by
    rw [sub_eq_add_neg,rpow_add hy,rpow_one]
  rw [mul_assoc (B/log 2),he] at ht
  nlinarith only [hh,ht]

#print axioms prime_weight
#print axioms scaled
end
end Arxiv.«2501.03234».ThetaShortDivisorWeights
