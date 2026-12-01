import RunnerResidueFibreCount

/-! Uniform bounds for all speeds compatible with a nonexact rational witness. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

noncomputable def allowed (H P a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 P).filter fun v => ∃ b : ℤ, (H:ℤ)*|(a:ℤ)*v-b*P|≤4*P

theorem mem_allowed {H P a v : ℕ} : v∈allowed H P a ↔
    (1≤v ∧ v≤P) ∧ ∃ b : ℤ, (H:ℤ)*|(a:ℤ)*v-b*P|≤4*P := by
  classical
  simp [allowed]

theorem normalized_error (H P a v : ℕ) (b : ℤ)
    (hc : (H:ℤ)*|(a:ℤ)*v-b*P| ≤ 4*P) :
    ∃ z : ℤ, (a:ℤ)*v-b*P=(P.gcd a:ℤ)*z ∧ H*P.gcd a*z.natAbs ≤ 4*P := by
  have ha : (P.gcd a:ℤ) ∣ (a:ℤ) := by exact_mod_cast Nat.gcd_dvd_right P a
  have hp : (P.gcd a:ℤ) ∣ (P:ℤ) := by exact_mod_cast Nat.gcd_dvd_left P a
  obtain ⟨z,hz⟩ := dvd_sub (dvd_mul_of_dvd_left ha (v:ℤ)) (dvd_mul_of_dvd_right hp b)
  refine ⟨z,hz,?_⟩
  rw [hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg (P.gcd a) : (0:ℤ)≤_),← Int.natCast_natAbs,
    ← mul_assoc] at hc
  exact_mod_cast hc

theorem gcd_budget {H P a v : ℕ} {b : ℤ}
    (hc : (H:ℤ)*|(a:ℤ)*v-b*P| ≤ 4*P) (hne : (a:ℤ)*v≠b*P) : H*P.gcd a ≤ 4*P := by
  obtain ⟨z,hz,hle⟩ := normalized_error H P a v b hc
  have hn : z ≠ 0 := by
    intro he
    rw [he,mul_zero] at hz
    exact hne (sub_eq_zero.mp hz)
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)).trans hle

theorem allowed_count {H P a : ℕ} (hH : 0<H) (hP : 0<P) (hbudget : H*P.gcd a ≤ 4*P) :
    H*(allowed H P a).card ≤ 24*P := by
  let g := P.gcd a
  let L := 4*P/(H*g)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hP
  have hc := residue_count (a:=a) (L:=L) hP (allowed H P a) (fun v h => (mem_allowed.mp h).1.2)
  have hcard : (allowed H P a).card ≤ (g+1)*(2*L+1) := by
    apply hc
    intro v hv
    obtain ⟨b,hb⟩ := (mem_allowed.mp hv).2
    obtain ⟨z,hz,hle⟩ := normalized_error H P a v b hb
    have hL : z.natAbs ≤ L := (Nat.le_div_iff_mul_le (Nat.mul_pos hH hg)).mpr (by
      simpa only [Nat.mul_comm z.natAbs] using hle)
    refine ⟨z,?_,Int.modEq_iff_dvd.mpr ⟨-b,?_⟩⟩
    · rw [← Int.natCast_natAbs]
      exact_mod_cast hL
    · rw [← hz]
      ring
  have hl : L*(H*g) ≤ 4*P := Nat.div_mul_le_self _ _
  change H*g ≤ 4*P at hbudget
  calc
    H*(allowed H P a).card ≤ H*((2*g)*(2*L+1)) := by
      gcongr
      exact hcard.trans (Nat.mul_le_mul_right _ (by omega))
    _ = 4*(L*(H*g))+2*(H*g) := by ring
    _ ≤ 24*P := by omega

#print axioms LonelyRunnerConjecture.HalfScale.gcd_budget
#print axioms LonelyRunnerConjecture.HalfScale.allowed_count

end LonelyRunnerConjecture.HalfScale
