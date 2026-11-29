import ThetaHardyMassExceptions
import ThetaPrimeDensity

/-! Summing local logarithmic exceptional-set energy on geometric shells. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyGeometricEnergy

theorem accumulate {f : ℕ → ℝ} (hf : ∀ n,0≤f n) {a : ℕ} (ha : 0<a) {B : ℝ} (hB : 0≤B)
    (shell : ∀ᶠ k : ℕ in atTop,(∑ n∈Ico (a*4^k) (a*4^(k+1)),f n)≤B*(4:ℝ)^k) :
    ∃ D : ℝ,0≤D ∧ ∀ X : ℕ,0<X → (∑ n∈range X,f n)≤D*X := by
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp shell
  let E := ∑ n∈range (a*4^k₀),f n
  let C := B+E+1
  have en : 0≤E := sum_nonneg (fun n _ => hf n)
  have cn : 0≤C := by dsimp [C];positivity
  have cb : B≤C := by dsimp [C];linarith
  have ce : E≤C := by dsimp [C];linarith
  have initial {k : ℕ} (le : k≤k₀) : (∑ n∈range (a*4^k),f n)≤C*4^k := by
    have sub : range (a*4^k) ⊆ range (a*4^k₀) := range_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))
    exact ((sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => hf n)).trans ce).trans
      (le_mul_of_one_le_right cn (one_le_pow₀ (by norm_num)))
  have scales (k : ℕ) : (∑ n∈range (a*4^k),f n)≤C*4^k := by
    induction k with
    | zero => exact initial (Nat.zero_le _)
    | succ k ih =>
      by_cases small : k<k₀
      · exact initial (by omega)
      · have lo : a*4^k≤a*4^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
        rw [←sum_range_add_sum_Ico _ lo]
        have v := add_le_add ih (h₀ k (by omega))
        exact v.trans (by rw [pow_succ];nlinarith only [mul_nonneg cn (show 0≤(4:ℝ)^k by positivity),
          mul_le_mul_of_nonneg_right cb (show 0≤(4:ℝ)^k by positivity)])
  refine ⟨4*C,by positivity,?_⟩
  intro X hX
  let k := Nat.log 4 X
  have upper : X≤a*4^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1<4) X).le.trans (Nat.le_mul_of_pos_left _ ha)
  have lower : 4^k≤X := Nat.pow_log_le_self 4 hX.ne'
  apply ((sum_le_sum_of_subset_of_nonneg (range_mono upper) (fun n _ _ => hf n)).trans (scales (k+1))).trans
  rw [pow_succ]
  have l : (4:ℝ)^k≤X := by exact_mod_cast lower
  nlinarith only [mul_le_mul_of_nonneg_left l cn]

end Arxiv.«2501.03234».ThetaHardyGeometricEnergy
#print axioms Arxiv.«2501.03234».ThetaHardyGeometricEnergy.accumulate
