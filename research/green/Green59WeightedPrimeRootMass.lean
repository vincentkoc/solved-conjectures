import Green59AbelPrefixDomination

/-! A finite Chebyshev-function bound controls inverse square roots of primes. -/
namespace Green59WeightedPrimeRootMass
open Finset Real Filter Green59AbelPrefixDomination

theorem prime_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ n.primesLE, f p = ∑ i ∈ range n, if (i+1).Prime then f (i+1) else 0 := by
  rw [Nat.primesLE_eq_filter_Icc_zero,sum_filter,← Nat.range_succ_eq_Icc_zero,sum_range_succ']
  simp [Nat.not_prime_zero]

theorem unrestricted (n : ℕ) : ∑ p ∈ n.primesLE, 1/sqrt p ≤ 2*sqrt n := by
  rw [prime_range]
  apply le_trans _ (reciprocal_sum n)
  apply sum_le_sum
  intro i _
  split_ifs <;> push_cast <;> first | rfl | positivity

theorem weighted_mass {K C : ℝ} (kp : 0 ≤ K) (cp : 0 ≤ C)
    (upper : ∀ n : ℕ, Chebyshev.theta n ≤ K*n+C) (n : ℕ) :
    ∑ p ∈ n.primesLE, log p / sqrt p ≤ 2*K*sqrt n+C := by
  let w (i : ℕ) := 1/sqrt ((i:ℝ)+1)
  let f (i : ℕ) := if (i+1).Prime then log (i+1:ℕ) else 0
  let g (i : ℕ) := K+(if i=0 then C else 0)
  have cap : ∀ n, ∑ i ∈ range n, f i ≤ ∑ i ∈ range n, g i := by
    intro m
    cases m with
    | zero => simp
    | succ m =>
      have eqn := prime_range (fun p : ℕ => log p) (m+1)
      rw [← Chebyshev.theta_eq_sum_primesLE_log] at eqn
      change (∑ i ∈ range (m+1), if (i+1).Prime then log (i+1:ℕ) else 0) ≤ _
      rw [← eqn]
      simpa [g,sum_add_distrib,mul_comm] using upper (m+1)
  have down : Antitone w := by
    intro i j h
    exact one_div_le_one_div_of_le (sqrt_pos_of_pos (by positivity))
      (sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right h 1))
  have dom := weighted (f:=f) (g:=g) (w:=w) (fun i => by dsimp [w];positivity) down cap n
  have eqL : ∑ p ∈ n.primesLE, log p / sqrt p = ∑ i ∈ range n, w i*f i := by
    rw [prime_range]
    apply sum_congr rfl
    intro i _
    simp only [w,f,Nat.cast_add,Nat.cast_one]
    split_ifs <;> ring
  have eqR : ∑ i ∈ range n, w i*g i = K*(∑ i ∈ range n,w i) + (if 0∈range n then C else 0) := by
    simp only [g,mul_add,sum_add_distrib,mul_ite,mul_zero,← sum_mul]
    rw [mul_comm K]
    simp [w]
  rw [eqL]
  apply dom.trans
  rw [eqR]
  have h := mul_le_mul_of_nonneg_left (reciprocal_sum n) kp
  change K*(∑ i ∈ range n, w i) ≤ _ at h
  split_ifs <;> linarith

theorem global_bound {K : ℝ} (kp : 0 ≤ K)
    (h : ∀ᶠ n : ℕ in atTop, Chebyshev.theta n ≤ K*n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, Chebyshev.theta n ≤ K*n+C := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨log 4*M,by positivity,?_⟩
  intro n
  by_cases hn : M ≤ n
  · have hp : 0 ≤ log 4*(M:ℝ) := by positivity
    linarith [hM n hn]
  · have sm : (n:ℝ) ≤ M := by exact_mod_cast (le_of_not_ge hn)
    have h₁ := Chebyshev.theta_le_log4_mul_x (x:=(n:ℝ)) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left sm (show 0 ≤ log 4 by positivity)
    nlinarith only [h₁,h₂,mul_nonneg kp (Nat.cast_nonneg n)]

theorem split_mass {Y Z : ℝ} {n : ℕ} (yn : (n:ℝ) ≤ Y) (z₁ : 1 < Z)
    {K C : ℝ} (kp : 0 ≤ K) (cp : 0 ≤ C)
    (upper : ∀ m : ℕ, Chebyshev.theta m ≤ K*m+C) :
    ∑ p ∈ n.primesLE, 1/sqrt p ≤ 2*sqrt Z+(2*K*sqrt Y+C)/log Z := by
  let S := n.primesLE.filter fun p : ℕ => (p:ℝ) ≤ Z
  have small : ∑ p ∈ S, 1/sqrt p ≤ 2*sqrt Z := by
    have incl : S ⊆ ⌊Z⌋₊.primesLE := by
      intro p hp
      obtain ⟨hn,hz⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hz,Nat.prime_of_mem_primesLE hn⟩
    have sl := sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => show 0 ≤ 1/sqrt i by positivity)
    exact sl.trans ((unrestricted _).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le (by linarith : 0 ≤ Z))) (by norm_num)))
  have lp := log_pos z₁
  have each (p : ℕ) (hp : p∈n.primesLE) :
      1/sqrt p ≤ (if (p:ℝ) ≤ Z then 1/sqrt p else 0) + (log p/sqrt p)/log Z := by
    have pp := (Nat.prime_of_mem_primesLE hp).one_le
    have pp' : (1:ℝ) ≤ p := by exact_mod_cast pp
    split_ifs with hz
    · have h : 0 ≤ (log p/sqrt p)/log Z :=
        div_nonneg (div_nonneg (log_nonneg pp') (sqrt_nonneg _)) lp.le
      linarith
    · rw [zero_add,le_div_iff₀ lp]
      have l := Real.log_le_log (show 0 < Z by linarith) (le_of_not_ge hz)
      simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using
        mul_le_mul_of_nonneg_right l (inv_nonneg.mpr (sqrt_nonneg _))
  have h := sum_le_sum each
  rw [sum_add_distrib,← sum_filter,← sum_div] at h
  have w := weighted_mass kp cp upper n
  have root := mul_le_mul_of_nonneg_left (sqrt_le_sqrt yn) (show 0 ≤ 2*K by positivity)
  apply h.trans
  exact add_le_add small (div_le_div_of_nonneg_right (w.trans (by linarith)) lp.le)

#print axioms Green59WeightedPrimeRootMass.split_mass

#print axioms Green59WeightedPrimeRootMass.prime_range
#print axioms Green59WeightedPrimeRootMass.unrestricted
#print axioms Green59WeightedPrimeRootMass.weighted_mass
#print axioms Green59WeightedPrimeRootMass.global_bound
end Green59WeightedPrimeRootMass
