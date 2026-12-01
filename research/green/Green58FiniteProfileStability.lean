import Green58FactorialLogMass

/-! A finite profile estimate at every sieve cutoff up to the smaller set size. -/

namespace Green58FiniteProfileStability
open Finset Real Green58PrimeCollisionBudget Green58WeightedProfileBudget
noncomputable section

theorem diagonal_cost {a b q : ℝ} (hq : 0 < q) (ha : q≤a) (hb : q≤b) :
    q*(1/a+1/b+2*min a b/(a*b)) ≤ 4 := by
  have a0 := hq.trans_le ha
  have b0 := hq.trans_le hb
  have oneA : q/a ≤ 1 := (div_le_one a0).mpr ha
  have oneB : q/b ≤ 1 := (div_le_one b0).mpr hb
  have two : q*min a b/(a*b) ≤ 1 := (div_le_one (mul_pos a0 b0)).mpr
    (mul_le_mul ha (min_le_right a b) (le_min a0.le b0.le) a0.le)
  calc
    _ = q/a + q/b + 2*(q*min a b/(a*b)) := by ring
    _ ≤ _ := by linarith

theorem log_budget {N Q : ℕ} (A B : Finset ℕ) (insideA : A ⊆ Icc 1 N)
    (insideB : B ⊆ Icc 1 N) (hQ : 1≤Q) (ha : Q≤A.card) (hb : Q≤B.card)
    (prime : ∀ a ∈ A, ∀ b ∈ B, (a+b).Prime) :
    discrepancy A B Q + logWeight Q ≤ log (N+1:ℕ)/2 + log 4 := by
  have hA : A.Nonempty := card_pos.mp (by omega)
  have hB : B.Nonempty := card_pos.mp (by omega)
  have fit (S : Finset ℕ) (h : S⊆Icc 1 N) : S ⊆ range (N+1) :=
    fun s hs => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (h hs)).2)
  have budget := bound A B (fit _ insideA) (fit _ insideB) hA hB prime (Q:=Q)
  have θ : theta Q ≤ log 4 * Q := by
    rw [theta, ← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q)
  have q : (0:ℝ)<Q := by exact_mod_cast (by omega : 0<Q)
  have cost := diagonal_cost q (by exact_mod_cast ha : (Q:ℝ)≤A.card)
    (by exact_mod_cast hb : (Q:ℝ)≤B.card)
  have m : ((min A.card B.card:ℕ):ℝ) = min (A.card:ℝ) B.card := by simp
  rw [m] at budget
  have c : 0 ≤ 1/(A.card:ℝ)+1/(B.card:ℝ)+2*min (A.card:ℝ) B.card/(A.card*B.card) := by positivity
  have charge := mul_le_mul_of_nonneg_right θ c
  have l := mul_le_mul_of_nonneg_left cost (show 0 ≤ log 4 by positivity)
  nlinarith only [budget,charge,l]

theorem size_scale {N Q : ℕ} {β : ℝ} (n : 1≤N) (h : (N:ℝ)^β ≤ Q) :
    β*log N ≤ logWeight Q+5 := by
  have n0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have qp := (Real.rpow_pos_of_pos n0 β).trans_le h
  have q0 : 0<Q := by exact_mod_cast qp
  have l := Real.log_le_log (Real.rpow_pos_of_pos n0 β) h
  rw [Real.log_rpow n0] at l
  linarith only [l,Green58FactorialLogMass.lower Q q0]

theorem scaled {N Q : ℕ} {β : ℝ} (A B : Finset ℕ) (inA : A⊆Icc 1 N) (inB : B⊆Icc 1 N)
    (hN : 1≤N) (hβ : 0<β) (cutoff : (N:ℝ)^β ≤ Q) (ha : Q≤A.card) (hb : Q≤B.card)
    (prime : ∀ a ∈ A, ∀ b ∈ B, (a+b).Prime) :
    2*β*discrepancy A B Q ≤ (1-2*β)*logWeight Q + 5 + β*(log 2+2*log 4) := by
  have n : (1:ℝ)≤N := by exact_mod_cast hN
  have n0 : (0:ℝ)<N := by linarith
  have q0 : 0<Q := by exact_mod_cast (Real.rpow_pos_of_pos n0 β).trans_le cutoff
  have l := Real.log_le_log (by positivity : (0:ℝ)<N+1) (show (N:ℝ)+1≤N*2 by linarith)
  rw [log_mul n0.ne' (by norm_num)] at l
  have u := log_budget A B inA inB q0 ha hb prime
  push_cast at u
  have m := size_scale hN cutoff
  nlinarith only [mul_le_mul_of_nonneg_left u hβ.le, mul_le_mul_of_nonneg_left l hβ.le,m]

#print axioms Green58FiniteProfileStability.diagonal_cost
#print axioms Green58FiniteProfileStability.log_budget
#print axioms Green58FiniteProfileStability.size_scale
#print axioms Green58FiniteProfileStability.scaled

end
end Green58FiniteProfileStability
