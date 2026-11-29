import ThetaHardyMaximalCutoff

/-! A single random coefficient in L³ controls every product cutoff at any exponent below 2/99. -/
noncomputable section
open MeasureTheory Real Filter
namespace Arxiv.«2501.03234».ThetaHardyMaximalRate
open ThetaHardyEndpointPowerSaving ThetaHardyCutoffVariation ThetaHardyCutoffEnergy ThetaHardyProductIncrements
open ThetaHardyEndpointDenominators ThetaProfiniteUnits

theorem envelope {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) : ∃ A : G → ℝ,
    (∀ x,0≤A x) ∧ Integrable (fun x => A x^3) haar ∧
      ∀ᵐ x ∂haar,∀ n : ℕ,0< n → |raw n x-endpoint x|≤A x*(n:ℝ)^(-b) := by
  obtain ⟨B,hB,hp,H⟩ := ThetaHardyMaximalCutoff.maximal hb h
  let A (x : G) := B x^(1/3:ℝ)
  have pos x : 0≤A x := rpow_nonneg (hp x) _
  have eq x : A x^3=B x := by
    dsimp [A]
    rw [←rpow_mul_natCast (hp x)]
    norm_num
  refine ⟨A,pos,?_,?_⟩
  · simpa only [eq] using hB
  filter_upwards [H] with x hx
  rintro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have jp : 0<(↑(j+1):ℝ) := by positivity
  rw [rpow_neg jp.le,←div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos jp b)]
  apply (pow_le_pow_iff_left₀ (mul_nonneg (abs_nonneg _) (rpow_nonneg jp.le _)) (pos x) (by decide : 3≠0)).mp
  rw [eq,mul_pow,←rpow_mul_natCast jp.le,mul_comm b (↑(3:ℕ):ℝ),mul_comm]
  exact hx j

#print axioms envelope
end Arxiv.«2501.03234».ThetaHardyMaximalRate
