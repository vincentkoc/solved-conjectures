import ThetaHardyLatticeEnvelope
import ThetaHardyBinomialResidual
import ThetaEvenRowTransfer

/-! At finite modulus the binomial prediction recovers the uncentered row total up to a uniform saturation error. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyCrossoverRows
open ThetaHardyBinomialWeights ThetaHardyBinomialResidual ThetaHardyBinomialSamples ThetaHardyPowerReflection
open ThetaSignedHardyPower ThetaSignedRowRemainder ThetaHardyMomentCutoff ThetaDiagonalConstant

def centerSum (k : ℕ) (d : ℝ) := ∑ j∈range k,coefficient k j*center (degree d j)
def missed (k : ℕ) (d : ℝ) (p : ℕ) := ∑ h∈evenRows p,value p h*(1-|value p h|^d)^k

lemma binomial (k : ℕ) (u : ℝ) : ∑ j∈range k,coefficient k j*u^(j+1)=1-(1-u)^k := by
  have h := add_pow (-u) (1:ℝ) k
  rw [sum_range_succ'] at h
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one] at h
  simp only [coefficient,neg_mul,sum_neg_distrib]
  have eq : (∑ j∈range k,((-1:ℝ)^(j+1)*(k.choose (j+1):ℝ))*u^(j+1))=
      ∑ j∈range k,(-u)^(j+1)*(k.choose (j+1):ℝ) := by
    apply sum_congr rfl
    intro j _
    rw [show -u=(-1:ℝ)*u by ring,mul_pow]
    ring
  rw [eq,show 1-u= -u+1 by ring,h]
  ring

lemma row (k : ℕ) (d y : ℝ) :
    ∑ j∈range k,coefficient k j*tilt (degree d j) y=y*(1-(1-|y|^d)^k) := by
  rw [←binomial,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [tilt,degree,mul_comm (↑(j+1):ℝ) d,Real.rpow_mul (abs_nonneg _),Real.rpow_natCast]
  ring

theorem identity {p : ℕ} [Fact p.Prime] (hp : p%2=1) (k : ℕ) (d : ℝ) :
    discrepancy k d p=centerSum k d-log p/2-diagonalConstant+missed k d p := by
  have S : (S p:ℝ)/p=∑ h∈evenRows p,value p h := by
    rw [ThetaEvenRowTransfer.original hp,Int.cast_sum,Finset.sum_div]
    rfl
  have eq : (∑ j∈range k,coefficient k j*moment p (degree d j))=
      (∑ h∈evenRows p,value p h)-missed k d p := by
    simp only [moment,Finset.mul_sum]
    rw [sum_comm]
    simp_rw [row]
    rw [missed,←sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    ring
  simp only [discrepancy,actual,mul_sub,sum_sub_distrib,eq,S,centerSum]
  ring

theorem bound {d : ℝ} (hd : 0<d) {k p : ℕ} (hk : 0<k) (hp : 0<p) :
    |missed k d p|≤(p:ℝ)*((1/d)^(1/d)*(k:ℝ)^(-(1/d))) := by
  let C := (1/d)^(1/d)*(k:ℝ)^(-(1/d))
  have nC : 0≤C := by dsimp [C];positivity
  have point (h : ℕ) : |value p h*(1-|value p h|^d)^k|≤C := by
    let y := |value p h|
    have y0 : 0≤y := abs_nonneg _
    have y1 : y≤1 := unit_value hp h
    have u1 := rpow_le_one y0 y1 hd.le
    rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr u1) k)]
    by_cases z : y=0
    · change y*_≤C
      rw [z,zero_mul]
      exact nC
    have H := ThetaHardyLatticeEnvelope.peak (one_div_pos.mpr hd) (rpow_pos_of_pos (lt_of_le_of_ne y0 (Ne.symm z)) d) u1 hk
    simpa only [←rpow_mul y0,mul_one_div_cancel hd.ne',rpow_one] using H
  have card : (evenRows p).card≤p := by
    exact (Finset.card_filter_le ..).trans (by rw [Nat.card_Ico];omega)
  calc _ ≤ ∑ h∈evenRows p,|value p h*(1-|value p h|^d)^k| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ _h∈evenRows p,C := sum_le_sum (fun h _ => point h)
       _ ≤ _ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) nC

#print axioms identity
#print axioms bound
end Arxiv.«2501.03234».ThetaHardyCrossoverRows
