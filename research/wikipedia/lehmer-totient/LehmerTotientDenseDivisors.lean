import LehmerTotientNextPrime

/-! # Dense divisors of composite Lehmer witnesses -/

namespace LehmerTotient.WitnessCounts

def DenseDivisors (n A : ℕ) : Prop :=
  ∀ y : ℝ, 1 ≤ y → y ≤ (n:ℝ) → ∃ d : ℕ, d ∣ n ∧ (d:ℝ) ≤ y ∧ y ≤ A*(d:ℝ)

private theorem dense_one {A : ℕ} (ha : 1 ≤ A) : DenseDivisors 1 A := by
  intro y lo hi
  refine ⟨1,dvd_rfl,by simpa using lo,?_⟩
  have ar : (1:ℝ) ≤ A := by exact_mod_cast ha
  have hh : y ≤ 1 := by simpa using hi
  simpa using hh.trans ar

private theorem dense_extend {D p A : ℕ} (dense : DenseDivisors D A) (hp : 0 < p)
    (gap : p ≤ A*D) : DenseDivisors (D*p) A := by
  intro y lo hi
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  by_cases old : y ≤ D
  · obtain ⟨d,dv,low,up⟩ := dense y lo old
    exact ⟨d,dv.trans (dvd_mul_right D p),low,up⟩
  by_cases cut : y ≤ p
  · exact ⟨D,dvd_mul_right D p,(le_of_not_ge old),cut.trans (by exact_mod_cast gap)⟩
  have midlo : 1 ≤ y/p := (le_div_iff₀ pp).mpr (by linarith)
  have midhi : y/p ≤ D := (div_le_iff₀ pp).mpr (by simpa only [Nat.cast_mul] using hi)
  obtain ⟨d,dv,low,up⟩ := dense (y/p) midlo midhi
  refine ⟨d*p,mul_dvd_mul_right dv p,?_,?_⟩
  · rw [Nat.cast_mul];exact (le_div_iff₀ pp).mp low
  · rw [Nat.cast_mul]
    simpa only [mul_assoc] using (div_le_iff₀ pp).mp up

theorem dense_divisors {n : ℕ} (witness : IsWitness n) :
    DenseDivisors n (2*n.primeFactors.card) := by
  let A := 2*n.primeFactors.card
  have nz := witness.1
  have count : 0 < n.primeFactors.card := Finset.card_pos.mpr
    ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      Nat.minFac_dvd _,by omega⟩⟩
  have extend (m : ℕ) : ∀ D : ℕ, D*m=n → DenseDivisors D A → DenseDivisors n A := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro D prod dense
      have dm : IsWitness (D*m) := prod ▸ witness
      by_cases done : m=1
      · rw [done,Nat.mul_one] at prod
        exact prod ▸ dense
      have mp : 0 < m := by
        by_contra! neg
        have zero : m=0 := by omega
        simp [zero] at prod
        omega
      have dp : 0 < D := by
        by_contra! neg
        have zero : D=0 := by omega
        simp [zero] at prod
        omega
      let p := m.minFac
      have pp : p.Prime := Nat.minFac_prime done
      have pm : p ∣ m := Nat.minFac_dvd m
      have recursed : m/p < m := Nat.div_lt_self mp pp.one_lt
      have subset : m.primeFactors ⊆ n.primeFactors := by
        intro t ht
        obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp ht
        exact Nat.mem_primeFactors.mpr ⟨pr,div.trans (prod ▸ dvd_mul_left m D),by omega⟩
      have next := next_prime_bound dm (by omega)
      have coeff := Nat.mul_le_mul (show D+1 ≤ 2*D by omega) (Finset.card_le_card subset)
      have gap : p ≤ A*D := next.trans (by dsimp only [A];nlinarith only [coeff])
      apply ih (m/p) recursed (D*p)
      · rw [Nat.mul_assoc,Nat.mul_div_cancel' pm,prod]
      · exact dense_extend dense pp.pos gap
  exact extend n 1 (Nat.one_mul n) (dense_one (by dsimp only [A];omega))

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.dense_divisors
