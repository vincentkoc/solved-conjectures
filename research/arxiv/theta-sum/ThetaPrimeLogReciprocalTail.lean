import ThetaCesaroReciprocalTail

/-! Transfer of a selected von Mangoldt mean to the inverse-square tail with a logarithmic weight. -/
namespace Arxiv.«2501.03234».ThetaPrimeLogReciprocalTail
open Finset Real Filter Topology ThetaNaturalPrimeMeans ThetaPrimeDensity
open ThetaCesaroReciprocalTail ThetaReciprocalTailAbel
noncomputable section

def b (P : ℕ → Prop) (n : ℕ) : ℝ := by classical exact if n.Prime ∧ P n then log n else 0

theorem nonneg_b (P : ℕ → Prop) (n : ℕ) : 0 ≤ b P n := by
  unfold b;split
  next h => exact log_nonneg (by exact_mod_cast h.1.one_le)
  next => rfl

theorem partial_sum (P : ℕ → Prop) (m : ℕ) :
    ∑ n∈range (m+1),b P n=∑ p∈primeSet P m,log p := by
  classical
  simp only [primeSet,Nat.primesLE_eq_filter_range,sum_filter,b]
  apply sum_congr rfl;intro n _
  by_cases h : n.Prime <;> simp [h]

theorem transfer (P : ℕ → Prop) {L : ℝ}
    (H : Tendsto (fun n : ℕ => selectedPsi P n/n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ j∈range n,b P j)/(n:ℝ)) atTop (𝓝 L) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have e : Tendsto (fun n : ℕ => (selectedPsi P n-(∑ j∈range n,b P j))/(n:ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n : ℕ => (0:ℝ)) tendsto_const_nhds
      ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop |C|)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      apply div_nonneg _ (Nat.cast_nonneg _)
      rw [partial_sum];exact sub_nonneg.mpr (selected_prime_weight_bounds P m).1
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have a := (selected_prime_weight_bounds P m).2.trans (hC (m:ℝ))
      have hp := Nat.cast_pos (α:=ℝ).mpr hn
      have hs := Real.sqrt_pos.mpr hp
      have v : C*sqrt (m:ℝ) ≤ |C| * sqrt ((m+1:ℕ):ℝ) := by
        apply mul_le_mul (le_abs_self _) _ (sqrt_nonneg _) (abs_nonneg _)
        exact sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ m))
      rw [partial_sum]
      apply (div_le_div_iff₀ hp hs).mpr
      calc _ ≤ (|C| * sqrt ((m+1:ℕ):ℝ))*sqrt ((m+1:ℕ):ℝ) := mul_le_mul_of_nonneg_right (a.trans v) hs.le
           _ = _ := by rw [mul_assoc,←sq,sq_sqrt hp.le]
  have t := H.sub e
  simp only [sub_zero] at t
  apply t.congr';exact Eventually.of_forall (fun n => by dsimp;ring)

theorem original (P : ℕ → Prop) {L : ℝ} (hL : 0 ≤ L)
    (H : Tendsto (fun n : ℕ => selectedPsi P n/n) atTop (𝓝 L)) :
    Summable (fun n => b P n*w n) ∧ Tendsto (fun Y : ℕ => (Y:ℝ)*tail (b P) Y) atTop (𝓝 L) :=
  ThetaCesaroReciprocalTail.original hL (nonneg_b P) (transfer P H)

#print axioms transfer
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeLogReciprocalTail
