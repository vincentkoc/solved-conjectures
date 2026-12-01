import Green33PrimeStrictPatch

/-! Uniform repair estimates at unchanged cyclic moduli from the Erdős 806 bound. -/

open Finset Filter Real
open scoped Pointwise Topology

namespace Green33PrimeRepair

/-- The integer-set upper bound of Alon, Bukh and Sudakov (Erdős problem 806). -/
def IntegerBound : Prop := ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → (A.card : ℝ) ≤ √n →
      ∃ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B ∧
        (B.card : ℝ) ≤ C * log (log n) / log n * √n

noncomputable def weight (q : ℕ) : ℝ := log (log q) / log q

theorem weight_tends : Tendsto weight atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem weight_compare {q n : ℕ} (hL : 2 ≤ log (q : ℝ)) (hq : 0 < q)
    (hn : q ≤ n) (hsq : n ≤ q ^ 2) :
    0 ≤ weight n ∧ weight n ≤ 2 * weight q := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hq.trans_le hn
  have hqn : (q : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (n : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hsq
  have hlog := log_le_log hp hqn
  have hlim := log_le_log hnp hnn
  rw [log_pow] at hlim
  have hQ : 0 < log (q : ℝ) := by linarith
  have hN : 0 < log (n : ℝ) := by linarith
  have hpos := log_nonneg (show 1 ≤ log (n : ℝ) by linarith)
  refine ⟨div_nonneg hpos hN.le, ?_⟩
  have htop := log_le_log hN hlim
  rw [log_mul (by norm_num) hQ.ne'] at htop
  norm_num only [Nat.cast_ofNat] at htop
  have htwo := log_le_log (by norm_num : (0 : ℝ) < 2) hL
  calc weight n ≤ log (log n) / log q := div_le_div_of_nonneg_left hpos hQ hlog
       _ ≤ (2 * log (log q)) / log q := by gcongr; linarith
       _ = 2 * weight q := by unfold weight; ring

/-- A quantitative same-order, distinct-summand repair for every sufficiently large modulus. -/
theorem repair_bound (h : IntegerBound) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : ℕ in atTop, ∀ (_ : NeZero q) (A : Finset (ZMod q)),
    ∃ S : Finset (ZMod q), A ⊆ S ∧
      (∀ x, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a + b = x) ∧
      (S.card : ℝ) ≤ A.card + K * weight q *
        (√q + (holes A).card + A.card) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hC
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨4 * D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 4,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2]
    with q hqn hq hL iq A
  let e := (targets A).card
  let n := max q (e ^ 2)
  have heq : e ≤ q := (card_le_univ (targets A)).trans_eq (ZMod.card q)
  have hqn' : q ≤ n := le_max_left ..
  have hen : e ^ 2 ≤ n := le_max_right ..
  have hsq : n ≤ q ^ 2 := max_le (by nlinarith) (Nat.pow_le_pow_left heq _)
  have hlog := weight_compare hL (by omega) hqn' hsq
  have hlogq : 0 ≤ weight q := by linarith [hlog.1, hlog.2]
  have he : (e : ℝ) ≤ √n :=
    le_sqrt_of_sq_le (by exact_mod_cast hen)
  have hcard : ((positiveLifts (targets A)).card : ℝ) ≤ √n := by
    exact (show ((positiveLifts (targets A)).card : ℝ) ≤ e by exact_mod_cast card_image_le).trans he
  obtain ⟨B, hc, hB⟩ := hn₀ n (hqn.trans hqn') _ (positiveLifts_subset hqn' _) hcard
  obtain ⟨S, hAS, hS, hstrict⟩ := repair hq A B hc
  refine ⟨S, hAS, hstrict, ?_⟩
  have hT : (e : ℝ) ≤ (holes A).card + (A.card : ℝ) := by exact_mod_cast targets_card A
  have hroot : √(n : ℝ) ≤ √q + (holes A).card + A.card := by
    rcases le_total (e ^ 2) q with h | h
    · simp only [n, max_eq_left h]
      linarith [(Nat.cast_nonneg (holes A).card : 0 ≤ ((holes A).card : ℝ)), (Nat.cast_nonneg A.card : 0 ≤ (A.card : ℝ))]
    · simp only [n, max_eq_right h, Nat.cast_pow, sqrt_sq (Nat.cast_nonneg e)]
      linarith [Real.sqrt_nonneg (q : ℝ)]
  have hB' : (B.card : ℝ) ≤ D * (2 * weight q) *
      (√q + (holes A).card + A.card) := by
    calc (B.card : ℝ) ≤ C * weight n * √n := by simpa [weight, mul_div_assoc] using hB
         _ ≤ D * weight n * √n := by
           exact mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_right (le_max_left ..) hlog.1) (sqrt_nonneg _)
         _ ≤ _ := by gcongr; exact hlog.2
  have hs' : (S.card : ℝ) ≤ A.card + 2 * (B.card : ℝ) := by exact_mod_cast hS
  linarith only [hs', hB']

end Green33PrimeRepair

#print axioms Green33PrimeRepair.repair_bound
