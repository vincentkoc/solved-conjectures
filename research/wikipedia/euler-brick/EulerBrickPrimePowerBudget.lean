import EulerBrickValuationLayers

/-! The finite prime-power divisibility certificate for the product of the original sides. -/

open Finset Real
namespace EulerBrick.Height

def selected (p : ℕ) : Prop := p.Prime ∧ (p%8=3 ∨ p%8=5)
instance (p : ℕ) : Decidable (selected p) := by unfold selected; infer_instance

/-- Logarithmic prime weight in the two nonresidue classes of two modulo eight. -/
noncomputable def mass (X : ℕ) : ℝ :=
  ∑ p ∈ (range (X+1)).filter selected, log p

noncomputable def logProduct {n : ℕ} (s : Fin n → ℕ+) : ℝ :=
  ∑ i, log (s i:ℕ)

private theorem side_budget (P : Finset ℕ) (a : ℕ) :
    ∑ p ∈ P, (a.factorization p:ℝ)*log p ≤ log a := by
  classical
  rw [log_nat_eq_sum_factorization,Finsupp.sum]
  calc ∑ p ∈ P, (a.factorization p:ℝ)*log p =
      ∑ p ∈ P.filter (·∈a.factorization.support), (a.factorization p:ℝ)*log p := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p _
        by_cases h : p ∈ a.factorization.support
        · rw [if_pos h]
        · rw [if_neg h,Finsupp.notMem_support_iff.mp h]; simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2) (by
        intro p h _
        have pp := Nat.prime_of_mem_primeFactors (show p ∈ a.primeFactors from h)
        exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast pp.one_le)))

theorem prime_power_budget {n : ℕ} {s : Fin n → ℕ+} (brick : IsEulerHyperBrick n s)
    (P : Finset ℕ) (hP : ∀ p ∈ P, selected p) (J : ℕ) :
    ∑ p ∈ P, (∑ j ∈ range J, (n-(j+1)*(p.sqrt+3)):ℕ)*log p ≤ logProduct s := by
  classical
  calc ∑ p ∈ P, (∑ j ∈ range J, (n-(j+1)*(p.sqrt+3)):ℕ)*log p ≤
      ∑ p ∈ P, (∑ i, (valuation s p i:ℝ))*log p := by
        apply sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast (hP p hp).1.one_le))
        exact_mod_cast valuation_budget brick (hP p hp).1 (hP p hp).2 J
    _ = ∑ i, ∑ p ∈ P, (valuation s p i:ℝ)*log p := by simp_rw [sum_mul]; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ => side_budget P (s i:ℕ)

/-- At cutoff k every prime counted by mass contributes at least one unit of logarithmic
weight for level j+1 whenever (j+1)(sqrt(p)+3) ≤ k. -/
theorem integrated_budget {n : ℕ} {s : Fin n → ℕ+} (brick : IsEulerHyperBrick n s) (J : ℕ) :
    ∑ k ∈ range n, ∑ j ∈ range J, mass ((k/(j+1)-3)^2) ≤ logProduct s := by
  classical
  let P := (range (n^2+1)).filter selected
  let K (k j : ℕ) := (k/(j+1)-3)^2
  have incl (k j : ℕ) (hk : k<n) : (range (K k j+1)).filter selected ⊆ P := by
    intro p hp
    obtain ⟨h,a⟩ := mem_filter.mp hp
    have bound : k/(j+1)-3 ≤ n := (Nat.sub_le ..).trans ((Nat.div_le_self ..).trans hk.le)
    exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.pow_le_pow_left bound 2
                                            have := mem_range.mp h; dsimp [K] at *; omega),a⟩
  have eq (k j : ℕ) (hk : k<n) : mass (K k j) =
      ∑ p ∈ P, if p ≤ K k j then log p else 0 := by
    have sets : (range (K k j+1)).filter selected = P.filter (fun p => p ≤ K k j) := by
      ext p
      constructor
      · intro hp
        exact mem_filter.mpr ⟨incl k j hk hp,by have := mem_range.mp (mem_filter.mp hp).1; omega⟩
      · intro hp
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2),
          (mem_filter.mp (mem_filter.mp hp).1).2⟩
    rw [mass,sets,sum_filter]
  have charge (j p : ℕ) (hp : p ∈ P) : ((range n).filter fun k => p≤K k j).card ≤ n-(j+1)*(p.sqrt+3) := by
    have pp : p.Prime := (mem_filter.mp hp).2.1
    have inside : (range n).filter (fun k => p≤K k j) ⊆ Ico ((j+1)*(p.sqrt+3)) n := by
      intro k hk
      obtain ⟨kn,pl⟩ := mem_filter.mp hk
      have root := Nat.sqrt_le_sqrt pl
      simp only [K,Nat.sqrt_eq'] at root
      have pos := Nat.sqrt_pos.mpr pp.pos
      have step : p.sqrt+3 ≤ k/(j+1) := by omega
      exact mem_Ico.mpr ⟨by simpa [mul_comm] using (Nat.le_div_iff_mul_le (by omega)).mp step,
        mem_range.mp kn⟩
    simpa using card_le_card inside
  have bd := prime_power_budget brick P (fun _ hp => (mem_filter.mp hp).2) J
  apply le_trans _ bd
  calc ∑ k ∈ range n, ∑ j ∈ range J, mass (K k j) =
      ∑ p ∈ P, ∑ j ∈ range J, ∑ k ∈ range n, if p≤K k j then log p else 0 := by
        rw [sum_comm]
        calc ∑ j ∈ range J, ∑ k ∈ range n, mass (K k j) =
            ∑ j ∈ range J, ∑ p ∈ P, ∑ k ∈ range n, if p≤K k j then log p else 0 := by
              apply sum_congr rfl
              intro j _
              rw [sum_comm]
              exact sum_congr rfl fun k hk => eq k j (mem_range.mp hk)
          _ = _ := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      push_cast
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast charge j p hp)
        (log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le))

#print axioms EulerBrick.Height.prime_power_budget
#print axioms EulerBrick.Height.integrated_budget
end EulerBrick.Height
