import Green53FiniteThresholdBands

/-! # An exact integer test and the first transitions -/

open scoped Pointwise

open Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold
open scoped Classical

theorem rate_monotone (K : ℕ) : Monotone (loss_rate K) := by
  intro d e de
  have p (j : ℕ) : (0:ℝ)<2^j := by positivity
  have o (j : ℕ) : (1:ℝ)≤2^j := one_le_pow₀ (by norm_num)
  have grow : (2:ℝ)^d≤2^e := pow_le_pow_right₀ (by norm_num) de
  have id (j : ℕ) : ((2:ℝ)^j-1)/2^j=1-1/2^j := by field_simp
  unfold loss_rate
  apply mul_le_mul grow _ (pow_nonneg (div_nonneg (sub_nonneg.mpr (o d)) (p d).le) _) (p e).le
  apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (o d)) (p d).le)
  rw [id d,id e]
  linarith [one_div_le_one_div_of_le (p d) grow]

theorem rank_antitone (d : ℕ) : Antitone (fun K => loss_rate K d) := by
  intro j k le
  have pos : (0:ℝ)<2^d := by positivity
  have floor : (1:ℝ)≤2^d := one_le_pow₀ (by norm_num)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (div_nonneg (sub_nonneg.mpr floor) pos.le)
    ((div_le_one pos).mpr (by linarith)) le) pos.le

theorem cutoff_mono : Monotone cutoff := by
  intro k l le
  have h := Nat.find_spec (large_phase l)
  change 1<loss_rate l (cutoff l) at h
  exact Nat.find_min' (large_phase k) (h.trans_le (rank_antitone (cutoff l) le))

theorem integer_phase (K d : ℕ) :
    1<loss_rate K d ↔ ((2:ℕ)^d)^K<2^d*(2^d-1)^K := by
  let M : ℕ := 2^d
  have one : 1≤M := Nat.one_le_two_pow
  have pos : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  have castSub : ((M-1:ℕ):ℝ)=(M:ℝ)-1 := by rw [Nat.cast_sub one]; norm_num
  have showrate : loss_rate K d=(M:ℝ)*(((M:ℝ)-1)/M)^K := by simp [loss_rate,M]
  rw [showrate,div_pow,←mul_div_assoc,lt_div_iff₀ (pow_pos pos K),one_mul,←castSub]
  change ((M:ℝ)^K<(M:ℝ)*((M-1:ℕ):ℝ)^K) ↔ _
  exact_mod_cast (Iff.rfl : M^K<M*(M-1)^K ↔ M^K<M*(M-1)^K)

theorem cutoff_le_test (K d : ℕ) : cutoff K≤d ↔ ((2:ℕ)^d)^K<2^d*(2^d-1)^K := by
  rw [←integer_phase]
  constructor
  · intro le
    exact (Nat.find_spec (large_phase K)).trans_le (rate_monotone K le)
  · exact fun h => Nat.find_min' (large_phase K) h

theorem cutoff_band {K d : ℕ} (lo : ¬((2:ℕ)^d)^K<2^d*(2^d-1)^K)
    (hi : ((2:ℕ)^(d+1))^K<2^(d+1)*(2^(d+1)-1)^K) : cutoff K=d+1 := by
  have a := mt (cutoff_le_test K d).mp lo
  have b := (cutoff_le_test K (d+1)).mpr hi
  omega

theorem low_thresholds (K : ℕ) :
    (1≤K ∧ K≤4 → cutoff K=2) ∧ (5≤K ∧ K≤15 → cutoff K=3) ∧
    (16≤K ∧ K≤42 → cutoff K=4) := by
  have endpoint (k j : ℕ) (lo : ¬((2:ℕ)^j)^k<2^j*(2^j-1)^k)
      (hi : ((2:ℕ)^(j+1))^k<2^(j+1)*(2^(j+1)-1)^k) := cutoff_band lo hi
  have h4 := endpoint 4 1 (by decide) (by decide)
  have h5 := endpoint 5 2 (by decide) (by decide)
  have h15 := endpoint 15 2 (by decide) (by decide)
  have h16 := endpoint 16 3 (by decide) (by decide)
  have h42 := endpoint 42 3 (by decide) (by decide)
  refine ⟨fun ⟨a,b⟩ => ?_,fun ⟨a,b⟩ => ?_,fun ⟨a,b⟩ => ?_⟩
  · have x := cutoff_mono a; have y := cutoff_mono b; rw [cutoff_one] at x; omega
  · have x := cutoff_mono a; have y := cutoff_mono b; omega
  · have x := cutoff_mono a; have y := cutoff_mono b; omega

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.rate_monotone
#print axioms Green53MedianQuotientThreshold.rank_antitone
#print axioms Green53MedianQuotientThreshold.cutoff_mono
#print axioms Green53MedianQuotientThreshold.integer_phase
#print axioms Green53MedianQuotientThreshold.cutoff_le_test
#print axioms Green53MedianQuotientThreshold.cutoff_band
#print axioms Green53MedianQuotientThreshold.low_thresholds
