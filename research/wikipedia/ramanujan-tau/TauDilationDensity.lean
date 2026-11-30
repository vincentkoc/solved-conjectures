import TauParityCounts

/-! # Densities after imposing finitely many exponent parity conditions -/

open Finset Filter
open scoped Topology
namespace RamanujanTau.ZeroDensity

/-- A sublinear counting error, expressed by bounds uniform at every cutoff. -/
def HasSlope (A : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, |A N - a*N| ≤ ε*N + C

lemma density_of_slope {A : ℕ → ℝ} {a : ℝ} (h : HasSlope A a) :
    Tendsto (fun N : ℕ => A N / N) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hC⟩ := h (ε/2) (by positivity)
  have hsmall := (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat C)).2 (ε/2) (by positivity)
  filter_upwards [hsmall,eventually_gt_atTop 0] with N hN hn
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hn
  rw [Real.dist_eq, show A N/N-a = (A N-a*N)/N by field_simp, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hpos] at hN
  linarith [hC N]

/-- If A(N) = B(N) + B(⌊N/p⌋), a slope a for A gives slope ap/(p+1) for B.
The proof tracks the single floor error in the count recurrence. -/
lemma slope_dilation {A B : ℕ → ℝ} {a : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hA : HasSlope A a) (hb : ∀ N : ℕ, 0 ≤ B N ∧ B N ≤ N)
    (hrec : ∀ N : ℕ, A N = B N + B (N/p)) : HasSlope B (a*p/(p+1)) := by
  let c := a*p/(p+1)
  change HasSlope B c
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hscale : a = c + c/p := by dsimp [c]; field_simp
  intro ε he
  obtain ⟨D,hD⟩ := hA (ε/4) (by positivity)
  let T := 4*(|D|+|c|+1)/ε
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨(1+|c|)*T,?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hN0 : 0 ≤ (N:ℝ) := by positivity
    by_cases hsmall : (N:ℝ) ≤ T
    · calc
        |B N - c*N| ≤ |B N| + |c*N| := abs_sub _ _
        _ ≤ (1+|c|)*N := by rw [abs_of_nonneg (hb N).1,abs_mul,abs_of_nonneg hN0]; linarith [(hb N).2]
        _ ≤ (1+|c|)*T := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ ≤ _ := by nlinarith
    · have hN : 0 < N := by by_contra! h; simp [Nat.eq_zero_of_le_zero h,hT.le] at hsmall
      have hprev := ih (N/p) (Nat.div_lt_self hN hp)
      have hfloor : ((N/p : ℕ):ℝ) ≤ (N:ℝ)/p := Nat.cast_div_le
      have hhalf : 2*((N/p : ℕ):ℝ) ≤ N := by
        have hle := (le_div_iff₀ hp0).mp hfloor
        nlinarith [mul_le_mul_of_nonneg_left hp2 (show 0 ≤ ((N/p : ℕ):ℝ) by positivity)]
      have hrem : (N:ℝ)/p - ((N/p : ℕ):ℝ) ≤ 1 := by
        have hl := Nat.mod_lt N (by omega : 0 < p)
        have heq := Nat.mod_add_div N p
        have haux : N ≤ p * (N / p) + p := by omega
        have hr : (N:ℝ) ≤ (p:ℝ)*((N/p : ℕ):ℝ) + p := by exact_mod_cast haux
        rw [sub_le_iff_le_add,div_le_iff₀ hp0]
        linarith [hr]
      have hconst : D + |c| ≤ (ε/4)*N := by
        have h := (div_lt_iff₀ he).mp (lt_of_not_ge hsmall : 4*(|D|+|c|+1)/ε < N)
        linarith [le_abs_self D]
      have ident : B N - c*N = (A N-a*N) - (B (N/p)-c*((N/p : ℕ):ℝ)) +
          c*((N:ℝ)/p-((N/p : ℕ):ℝ)) := by rw [hrec,hscale]; ring
      rw [ident]
      calc
        _ ≤ (|A N-a*N| + |B (N/p)-c*((N/p : ℕ):ℝ)|) + |c*((N:ℝ)/p-((N/p : ℕ):ℝ))| :=
          (abs_add_le ..).trans (add_le_add_left (abs_sub _ _) _)
        _ ≤ _ := by
          rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hfloor)]
          nlinarith [hD N,mul_le_mul_of_nonneg_left hrem (abs_nonneg c),
            mul_le_mul_of_nonneg_left hhalf he.le]

#print axioms RamanujanTau.ZeroDensity.density_of_slope
#print axioms RamanujanTau.ZeroDensity.slope_dilation
end RamanujanTau.ZeroDensity
