import ThetaOddMobiusDensity
import ThetaHyperbolaDilation

/-! The primitive odd hyperbola has density two over pi squared relative to H log H. -/
noncomputable section
open Finset Real Topology Filter
namespace Arxiv.«2501.03234».ThetaPrimitiveHyperbolaAsymptotic
open ThetaOddHyperbolaCount ThetaOddHyperbolaSieve ThetaHardyExtremeCutoff ThetaHyperbolaDilation

def term (H k : ℕ) : ℝ := if k∈Icc 1 H then coeff k*((raw (H/(k*k)):ℝ)/scale H) else 0

lemma complete (H : ℕ) : (∑' k,term H k)=((labels H).card:ℝ)/scale H := by
  rw [tsum_eq_sum (s:=Icc 1 H) (fun k hk => by simp [term,hk]),identity,sum_div]
  apply sum_congr rfl
  intro k hk
  rw [term,if_pos hk]
  ring

theorem normalized : Tendsto (fun H : ℕ => ((labels H).card:ℝ)/scale H) atTop (𝓝 (2/π^2)) := by
  have each (k : ℕ) : Tendsto (fun H => term H k) atTop (𝓝 (coeff k/(k:ℝ)^2/4)) := by
    by_cases hk : k=0
    · subst k;simp [term]
    have kp := Nat.pos_of_ne_zero hk
    have h := (term_limit (Nat.mul_pos kp kp)).const_mul (coeff k)
    have e : coeff k*((1/4:ℝ)/(k*k:ℕ))=coeff k/(k:ℝ)^2/4 := by push_cast;ring
    rw [e] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k] with H hH
    rw [term,if_pos (mem_Icc.mpr ⟨kp,hH⟩)]
  have b : ∀ᶠ H : ℕ in atTop,∀ k, ‖term H k‖≤4/(k:ℝ)^2 := by
    filter_upwards [eventually_gt_atTop 0] with H hH k
    unfold term
    split_ifs with h
    · have kp := (mem_Icc.mp h).1
      have hl := term_bound hH (Nat.mul_pos kp kp)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (scale_pos hH).le)]
      calc
        _ ≤ 1*((raw (H/(k*k)):ℝ)/scale H) := mul_le_mul_of_nonneg_right (bound k) (div_nonneg (Nat.cast_nonneg _) (scale_pos hH).le)
        _ ≤ _ := by simpa [pow_two] using hl
    · simp;positivity
  have summ : Summable (fun k : ℕ => 4/(k:ℝ)^2) := by
    simpa [div_eq_mul_inv] using hasSum_zeta_two.summable.mul_left 4
  have K := tendsto_tsum_of_dominated_convergence summ each b
  simp only [complete] at K
  rw [tsum_div_const,ThetaOddMobiusDensity.original,show (8:ℝ)/π^2/4=2/π^2 by ring] at K
  exact K

#print axioms normalized
end Arxiv.«2501.03234».ThetaPrimitiveHyperbolaAsymptotic
