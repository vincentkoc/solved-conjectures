import Green45MovedResidueDebt

/-! # Total capacity in a terminal prime interval, by reversing the divisor sum -/

namespace Green45MovedTailCapacity

open Finset Real

def tail (Y N : ℕ) := N.primesLE.filter (fun p => Y < p)

theorem hyperbola {Y N : ℕ} (yp : 0 < Y) :
    ∑ p ∈ tail Y N, N/p ≤ ∑ j ∈ Icc 1 (N/Y), (N/j).primeCounting := by
  calc
    _ = ∑ p ∈ tail Y N, ((Icc 1 (N/Y)).filter fun j => j ≤ N/p).card := by
      apply sum_congr rfl
      intro p hp
      have divs : N/p ≤ N/Y := Nat.div_le_div_left (mem_filter.mp hp).2.le yp
      have eq : ((Icc 1 (N/Y)).filter fun j => j ≤ N/p) = Icc 1 (N/p) := by
        ext j
        simp only [mem_filter,mem_Icc]
        omega
      simp [eq]
    _ = ∑ j ∈ Icc 1 (N/Y), ((tail Y N).filter fun p => j ≤ N/p).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have jp := (mem_Icc.mp hj).1
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply card_le_card
      intro p hp
      obtain ⟨mem,divs⟩ := mem_filter.mp hp
      obtain ⟨prime,_⟩ := mem_filter.mp mem
      have pr := (Nat.mem_primesLE.mp prime).2
      refine Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le jp).mpr ?_,pr⟩
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le pr.pos).mp divs

/-- A linear prime-counting envelope on [Y,N] costs only one harmonic sum. -/
theorem tail_bound {Y N : ℕ} {A : ℝ} (yp : 0 < Y) (yn : Y ≤ N) (ap : 0 ≤ A)
    (env : ∀ n, Y ≤ n → n ≤ N → (n.primeCounting:ℝ) ≤ A*n) :
    (∑ p ∈ tail Y N, (((N/p : ℕ):ℝ)+1)) ≤ A*N*(2+log ((N:ℝ)/Y)) := by
  have npos : 0 < N := yp.trans_le yn
  have yr : (0:ℝ) < Y := by exact_mod_cast yp
  have divpos : 0 < N/Y := Nat.div_pos yn yp
  have count : ((tail Y N).card : ℝ) ≤ (N.primeCounting:ℝ) := by
    exact_mod_cast (show (tail Y N).card ≤ N.primeCounting by simpa [tail] using card_le_card (filter_subset (fun p => Y < p) N.primesLE))
  have one (j : ℕ) (hj : j ∈ Icc 1 (N/Y)) : ((N/j).primeCounting : ℝ) ≤ A*N*(j:ℝ)⁻¹ := by
    obtain ⟨jp,top⟩ := mem_Icc.mp hj
    have ynj : Y ≤ N/j := (Nat.le_div_iff_mul_le jp).mpr (by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le yp).mp top)
    have upper := env (N/j) ynj (Nat.div_le_self ..)
    have loss : ((N/j:ℕ):ℝ) ≤ (N:ℝ)/j := Nat.cast_div_le
    calc
      _ ≤ _ := upper
      _ ≤ A*((N:ℝ)/j) := mul_le_mul_of_nonneg_left loss ap
      _ = _ := by rw [div_eq_mul_inv]; ring
  have harm : (∑ j ∈ Icc 1 (N/Y), (j:ℝ)⁻¹) ≤ 1+log ((N:ℝ)/Y) := by
    have h := harmonic_le_one_add_log (N/Y)
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h.trans (add_le_add_right (log_le_log (by exact_mod_cast divpos) (Nat.cast_div_le ..)) 1)
  have hp : (∑ p ∈ tail Y N, ((N/p:ℕ):ℝ)) ≤ ∑ j ∈ Icc 1 (N/Y), ((N/j).primeCounting:ℝ) := by exact_mod_cast hyperbola (N:=N) yp
  have h := hp.trans (sum_le_sum one)
  rw [← mul_sum] at h
  rw [sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  linarith only [h,mul_le_mul_of_nonneg_left harm (mul_nonneg ap (Nat.cast_nonneg N)),count.trans (env N yn le_rfl)]

end Green45MovedTailCapacity

#print axioms Green45MovedTailCapacity.tail
#print axioms Green45MovedTailCapacity.hyperbola
#print axioms Green45MovedTailCapacity.tail_bound
