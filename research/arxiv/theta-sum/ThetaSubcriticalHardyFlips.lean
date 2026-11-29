import ThetaHardyFlipSeparation

/-! Finite signed Hardy profiles vary by o(1/p) under the prime-coordinate involution. -/
noncomputable section
open Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaSubcriticalHardyFlips
open ThetaHardyPowerFunction ThetaProfiniteUnits ThetaHardyFlipSeparation ThetaHardyFlipTerms
open ThetaHardyFlipMass ThetaPrimeCoordinateFlip ThetaHardyPowerReflection

def budget (d : ℝ) := 2*∑' z,massTerm d z

theorem oscillation {p : ℕ} (hp : p.Prime) {d : ℝ} (hd : 0<d) (x : G) :
    |mark d (flip hp*x)-mark d x| ≤ scale p d*budget d := by
  let f := fun z => changeAt hp d x (stretch p z)
  have hf : Summable f := ((summable_term hd (flip hp*x)).sub (summable_term hd x)).comp_injective (inject hp)
  have M := (norm_tsum_le_tsum_norm hf.norm).trans
    (hf.norm.tsum_le_tsum (fun z => (Real.norm_eq_abs _).trans_le (major p hp d x z))
      ((summable hd).mul_left (2*scale p d)))
  rw [all hp hd x]
  rw [Real.norm_eq_abs,tsum_mul_left] at M
  exact M.trans_eq (by unfold budget;ring)

lemma scaled (d : ℝ) {p : ℕ} (hp : 0<p) : (p:ℝ)*scale p d=((p:ℝ)^d)⁻¹ := by
  have h : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  rw [scale,one_div,Real.inv_rpow h.le,Real.rpow_add h,Real.rpow_one,mul_inv_rev]
  field_simp

theorem negligible {d : ℝ} (hd : 0<d) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,∀ x,(p:ℝ)*|mark d (flip hp*x)-mark d x|≤ε := by
  have vanish := ((tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop.mul_const (budget d)
  simp only [zero_mul] at vanish
  filter_upwards [vanish.eventually_le_const he] with p small hp x
  calc _ ≤ (p:ℝ)*(scale p d*budget d) := mul_le_mul_of_nonneg_left (oscillation hp hd x) (Nat.cast_nonneg _)
       _ ≤ ε := by rw [←mul_assoc,scaled d hp.pos];exact small

#print axioms oscillation
#print axioms negligible
end Arxiv.«2501.03234».ThetaSubcriticalHardyFlips
