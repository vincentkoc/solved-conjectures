import ThetaHardyPrimeOrbitMean
import ThetaHardyFlipSeparation

/-! The centred prime-coordinate covariance is an absolutely convergent series
over the rows whose modulus contains that prime. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyCoordinateCovariance
open ThetaHardyFlipTerms ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaHardyPowerTail
open ThetaHardyPrimeOrbitMean ThetaHardyPrimeOrbitRows ThetaHardyTranslatedRows ThetaProfiniteUnits
open ThetaSignedExtremeSpectrum

def coefficient {p : ℕ} (hp : p.Prime) (d : ℝ) (x : G) (z : ℕ×ℕ) :=
  if primitive (stretch p z) then weight z^(1+d)*corr hp z.1 z.2 x else 0
def covariance {p : ℕ} (hp : p.Prime) (d : ℝ) (x : G) :=
  mean hp fun v => mark d (shift hp v*x)*test p (shift hp v*x)
def averaged {p : ℕ} (hp : p.Prime) (d : ℝ) (x : G) (z : ℕ×ℕ) :=
  mean hp fun v => term d z (shift hp v*x)*test p (shift hp v*x)

lemma mean_smul {p : ℕ} (hp : p.Prime) (a : ℝ) (f : (ZMod p)ˣ → ℝ) :
    mean hp (fun v => a*f v)=a*mean hp f := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [mean,←mul_sum]
  ring

lemma major {p : ℕ} (hp : p.Prime) (d : ℝ) (x : G) (z : ℕ×ℕ) :
    ‖coefficient hp d x z‖ ≤ weight z^(1+d) := by
  unfold coefficient
  have W := rpow_nonneg (weight_nonneg z) (1+d)
  split_ifs
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg W]
    exact (mul_le_mul_of_nonneg_left (corr_bound ..) W).trans_eq (mul_one _)
  · simpa using W

lemma vanish {p : ℕ} (hp : p.Prime) (ho : p%2=1) (d : ℝ) (x : G) {z : ℕ×ℕ} (hb : ¬p∣z.2) :
    averaged hp d x z=0 := by
  let : NeZero z.2 := ⟨fun h => hb (h ▸ dvd_zero p)⟩
  have eq (v : (ZMod p)ˣ) : term d z (shift hp v*x)=term d z x := by
    simp only [term,fixed_row hp hb]
  simp only [averaged,eq,mean_smul,balanced hp ho,mul_zero]

lemma expanded {p : ℕ} (hp : p.Prime) (d : ℝ) (x : G) (z : ℕ×ℕ) :
    averaged hp d x (stretch p z)=scale p d*coefficient hp d x z := by
  by_cases h : primitive (stretch p z)
  · simp only [averaged,term,h,if_true,coefficient,factor]
    rw [show (fun v : (ZMod p)ˣ => cylindrical (stretch p z) (shift hp v*x)*(scale p d*weight z^(1+d))*test p (shift hp v*x))=
      (fun v => (scale p d*weight z^(1+d))*(cylindrical (z.1,p*z.2) (shift hp v*x)*test p (shift hp v*x))) by funext v; unfold stretch; ring]
    rw [mean_smul,mul_assoc]
    rfl
  · simp [averaged,term,h,coefficient,mean_const]

theorem exact_series {p : ℕ} (hp : p.Prime) (ho : p%2=1) {d : ℝ} (hd : 0<d) (x : G) :
    covariance hp d x=scale p d*∑' z,coefficient hp d x z := by
  let : Fact p.Prime := ⟨hp⟩
  have hs (v : (ZMod p)ˣ) : Summable (fun z => term d z (shift hp v*x)*test p (shift hp v*x)) :=
    (summable_term hd _).mul_right _
  have eq : covariance hp d x=∑' z,averaged hp d x z := by
    unfold covariance averaged mean mark
    simp_rw [←tsum_mul_right]
    rw [tsum_div_const,Summable.tsum_finsetSum (fun v _ => hs v)]
  rw [eq,← (ThetaHardyFlipSeparation.inject hp).tsum_eq (f:=averaged hp d x) (by
    rintro ⟨u,b⟩ h
    by_cases hb : p∣b
    · obtain ⟨k,rfl⟩ := hb
      exact ⟨(u,k),rfl⟩
    · exact (h (vanish hp ho d x hb)).elim)]
  simp_rw [expanded,tsum_mul_left]

#print axioms major
#print axioms exact_series
end Arxiv.«2501.03234».ThetaHardyCoordinateCovariance
