import NearSquareTranslatedRootCount

/-! Sum the full multiplicities of each prime over translated near-squares. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset Real

def nearValue (n : ℕ) := n^2+1

theorem log_value (n : ℕ) :
    log (nearValue n) = ∑ p ∈ (nearValue n).primeFactors, ((nearValue n).factorization p:ℝ)*log p := by
  have hn : nearValue n ≠ 0 := by simp [nearValue]
  have prod := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization hn)
  push_cast at prod
  calc
    _ = log (∏ p ∈ (nearValue n).primeFactors, (p:ℝ)^(nearValue n).factorization p) := congrArg log prod
    _ = _ := by
      rw [Real.log_prod]
      · simp only [Real.log_pow]
      · intro p hp
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem divisor_layers {u p L : ℕ} (hu : u ≠ 0) (hp : p.Prime) (le : u.factorization p ≤ L) :
    u.factorization p = ∑ j ∈ range L, (if p^(j+1) ∣ u then 1 else 0) := by
  classical
  have eq : (range L).filter (fun j => p^(j+1) ∣ u) = range (u.factorization p) := by
    ext j
    simp only [mem_filter,mem_range,hp.pow_dvd_iff_le_factorization hu]
    omega
  simp only [← sum_filter, sum_const,smul_eq_mul,mul_one,eq,card_range]

theorem depth_le {A N i : ℕ} (hi : i < N) {p : ℕ} (hp : p.Prime) :
    (nearValue (A+i)).factorization p ≤ Nat.log p (nearValue (A+N)) := by
  have hn : nearValue (A+i) ≠ 0 := by simp [nearValue]
  apply Nat.le_log_of_pow_le hp.one_lt
  have dv := (hp.pow_dvd_iff_le_factorization hn).mpr (le_rfl : (nearValue (A+i)).factorization p ≤ _)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dv).trans (by unfold nearValue; gcongr)

theorem window_layers (A N : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ i ∈ range N, (nearValue (A+i)).factorization p =
      ∑ j ∈ range (Nat.log p (nearValue (A+N))),
        ((range N).filter (fun i => p^(j+1) ∣ (A+i)^2+1)).card := by
  classical
  calc
    _ = ∑ i ∈ range N, ∑ j ∈ range (Nat.log p (nearValue (A+N))),
        (if p^(j+1) ∣ nearValue (A+i) then 1 else 0) := by
      exact sum_congr rfl fun i hi => divisor_layers (by simp [nearValue]) hp (depth_le (mem_range.mp hi) hp)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      change (∑ i ∈ range N, if p^(j+1) ∣ (A+i)^2+1 then 1 else 0) = _
      rw [← sum_filter]
      simp

private theorem geometric_tail (p : ℝ) (hp : 1<p) (L : ℕ) :
    ∑ j ∈ range L, (1:ℝ)/p^(j+1) ≤ 1/(p-1) := by
  have pos := zero_lt_one.trans hp
  have eq : (∑ j ∈ range L, (1:ℝ)/p^(j+1)) + (1/p^L)/(p-1) = 1/(p-1) := by
    induction L with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,←ih]
      have step : 1/p^(k+1)+(1/p^(k+1))/(p-1)=(1/p^k)/(p-1) := by
        rw [pow_succ]
        field_simp [ne_of_gt pos,sub_ne_zero.mpr hp.ne']
        ring
      linarith
  linarith [show 0 ≤ (1/p^L)/(p-1) by positivity]

theorem odd_prime_weight (A N : ℕ) {p : ℕ} (hp : p.Prime) (odd : 2<p) :
    (∑ i ∈ range N, ((nearValue (A+i)).factorization p:ℝ)) * log p ≤
      2*N*(log p/(p-1))+2*log (nearValue (A+N)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let L := Nat.log p (nearValue (A+N))
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have nz : nearValue (A+N) ≠ 0 := by simp [nearValue]
  have castp : 0<(p:ℝ) := by positivity
  have b (j : ℕ) : (((range N).filter (fun i => p^(j+1) ∣ (A+i)^2+1)).card:ℝ) ≤
      2*N*(1/(p:ℝ)^(j+1))+2 := by
    have h := odd_power_window hp odd (Nat.zero_lt_succ j) A N
    have d : ((N/p^(j+1):ℕ):ℝ)*(p:ℝ)^(j+1) ≤ N := by exact_mod_cast Nat.div_mul_le_self N (p^(j+1))
    have e := (le_div_iff₀ (pow_pos castp _)).mpr d
    have c : (((range N).filter (fun i => p^(j+1) ∣ (A+i)^2+1)).card:ℝ) ≤
        2*((N/p^(j+1):ℕ):ℝ)+2 := by exact_mod_cast (show _ ≤ 2*(N/p^(j+1))+2 by omega)
    linarith only [c,e,show (N:ℝ)*(1/(p:ℝ)^(j+1))=N/(p:ℝ)^(j+1) by ring]
  have total : (∑ i ∈ range N, ((nearValue (A+i)).factorization p:ℝ)) ≤
      2*N*(1/((p:ℝ)-1))+2*L := calc
    _ = ∑ j ∈ range L, (((range N).filter (fun i => p^(j+1) ∣ (A+i)^2+1)).card:ℝ) := by
      exact_mod_cast window_layers A N hp
    _ ≤ _ := sum_le_sum fun j _ => b j
    _ = 2*N*(∑ j ∈ range L, 1/(p:ℝ)^(j+1))+2*L := by rw [sum_add_distrib,← mul_sum]; simp [mul_comm]
    _ ≤ _ := by gcongr; exact geometric_tail _ pp _
  have pL : (p:ℝ)^L ≤ (nearValue (A+N):ℝ) := by exact_mod_cast Nat.pow_log_le_self p nz
  have lg := Real.log_le_log (pow_pos castp L) pL
  rw [Real.log_pow] at lg
  have est := mul_le_mul_of_nonneg_right total (Real.log_pos pp).le
  calc
    _ ≤ _ := est
    _ = 2*N*(log p/(p-1))+2*((L:ℝ)*log p) := by ring
    _ ≤ _ := by linarith

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.log_value
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.window_layers
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.odd_prime_weight

end PrimesAndPerfectSquares.PrimitiveFactors
