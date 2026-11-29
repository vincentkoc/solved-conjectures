import ThetaHardyProfileZeros
import ThetaQuadraticHardySign
import ThetaHaarUnitLevel

/-! Size and support of the change in a Hardy mark when a single odd prime coordinate is reversed. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyFlipTerms
open ThetaHardyPowerFunction ThetaHardyPowerPeriods ThetaHardyPowerReflection ThetaProfiniteUnits
open ThetaPrimeCoordinateFlip ThetaHaarUnitLevel ThetaSignedExtremeSpectrum ThetaHardyPowerTail

def scale (p : ℕ) (d : ℝ) := (1/(p : ℝ))^(1+d)
def stretch (p : ℕ) (z : ℕ×ℕ) := (z.1,p*z.2)
def changeAt {p : ℕ} (hp : p.Prime) (d : ℝ) (x : G) (z : ℕ×ℕ) :=
  term d z (flip hp*x)-term d z x
def massTerm (d : ℝ) (z : ℕ×ℕ) := if primitive z then weight z^(1+d) else 0
def anchor : ℕ×ℕ := (1,1)

lemma scale_pos {p : ℕ} (hp : p.Prime) (d : ℝ) : 0<scale p d := by
  have h : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  unfold scale
  positivity

lemma factor (p : ℕ) (d : ℝ) (z : ℕ×ℕ) : weight (stretch p z)^(1+d)=scale p d*weight z^(1+d) := by
  have h : weight (stretch p z)=(1/(p:ℝ))*weight z := by
    simp [weight,stretch,one_div,mul_inv_rev,mul_comm,mul_left_comm]
  rw [h,Real.mul_rpow (by positivity) (weight_nonneg _),scale]

lemma primitive_down {z : ℕ×ℕ} {p : ℕ} (h : primitive (stretch p z)) : primitive z := by
  obtain ⟨hu,hb,hc⟩ := h
  change (p*z.2)%2=1 at hb
  rw [Nat.mul_mod] at hb
  refine ⟨hu,?_,Nat.Coprime.of_dvd_right (Nat.dvd_mul_left z.2 p) hc⟩
  by_contra hn
  have h0 : z.2%2=0 := by omega
  simp [h0] at hb

lemma unchanged {p : ℕ} (hp : p.Prime) {z : ℕ×ℕ} (hz : ¬p∣z.2) (d : ℝ) (x : G) :
    changeAt hp d x z=0 := by
  have hpos : 0<z.2 := Nat.pos_of_ne_zero (fun h => hz (h ▸ dvd_zero p))
  let : NeZero z.2 := ⟨hpos.ne'⟩
  have h : cylindrical z (flip hp*x)=cylindrical z x := fixed hp hz (local_period z) x
  simp [changeAt,term,h]

lemma first {p : ℕ} (hp : p.Prime) (ho : p%2=1) (d : ℝ) (x : G) :
    |changeAt hp d x (stretch p anchor)|=2*scale p d := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have prim : primitive (1,p) := by simp [primitive,ho]
  have neg : cylindrical (1,p) (flip hp*x)= -cylindrical (1,p) x := by
    unfold cylindrical
    rw [cylinder_eq (local_period (1,p)),cylinder_eq (local_period (1,p)),map_mul,flip_reduce hp,at_prime hp,neg_one_mul]
    exact at_unit prim hp.one_lt _
  have wa : weight (1,p)^(1+d)=scale p d := by simp [weight,scale]
  have ab : |cylindrical (1,p) x|=1 := abs_sign _ _
  simp only [changeAt,stretch,anchor,mul_one,term,prim,if_true,neg,wa]
  rw [show -cylindrical (1,p) x*scale p d-cylindrical (1,p) x*scale p d=
    (-2)*cylindrical (1,p) x*scale p d by ring,abs_mul,abs_mul,ab,abs_of_pos (scale_pos hp d)]
  norm_num

lemma major (p : ℕ) (hp : p.Prime) (d : ℝ) (x : G) (z : ℕ×ℕ) :
    |changeAt hp d x (stretch p z)| ≤ (2*scale p d)*massTerm d z := by
  by_cases h : primitive (stretch p z)
  · simp only [changeAt,term,h,if_true,massTerm,primitive_down h,factor]
    rw [← sub_mul,abs_mul,abs_of_nonneg (mul_nonneg (scale_pos hp d).le (rpow_nonneg (weight_nonneg _) _))]
    have b := abs_sub (cylindrical (stretch p z) (flip hp*x)) (cylindrical (stretch p z) x)
    have H (y : G) : |cylindrical (stretch p z) y|=1 := abs_sign _ _
    rw [H,H] at b
    exact (mul_le_mul_of_nonneg_right b (mul_nonneg (scale_pos hp d).le (rpow_nonneg (weight_nonneg _) _))).trans_eq (by ring)
  · simp only [changeAt,term,h,if_false,sub_self,abs_zero]
    apply mul_nonneg (by linarith only [scale_pos hp d])
    unfold massTerm
    split_ifs
    · exact rpow_nonneg (weight_nonneg _) _
    · exact le_rfl

#print axioms unchanged
#print axioms first
#print axioms major
end Arxiv.«2501.03234».ThetaHardyFlipTerms
