import ThetaParityNumeratorEnergy
import ThetaNondivisibleCone
import ThetaIntervalKernel
import Mathlib.Data.ZMod.ValMinAbs

/-! Fourier control for a whole arithmetic parity row at an odd, possibly composite, denominator. -/
namespace Arxiv.«2501.03234».ThetaReciprocalRowTransform
open Finset ThetaFourier ThetaIntervalKernel ThetaNondivisibleCone ThetaParityNumeratorEnergy
noncomputable section
variable {u : ℕ} [NeZero u]

def mag (x : ZMod u) := x.valMinAbs.natAbs

theorem weight_mag {x : ZMod u} (hx : x≠0) : weight x≤(u:ℝ)/(mag x:ℝ) := by
  have hn : 0< mag x := by
    by_contra! h
    have hz : x.valMinAbs.natAbs=0 := Nat.le_zero.mp h
    exact hx (by simpa using hz)
  have he : x=(mag x:ℕ) ∨ x= -((mag x:ℕ):ZMod u) := by
    rcases x.valMinAbs.natAbs_eq with h | h
    · left
      have hh := congrArg (fun z : ℤ => (z:ZMod u)) h
      simpa only [mag,ZMod.coe_valMinAbs,Int.cast_natCast] using hh
    · right
      have hh := congrArg (fun z : ℤ => (z:ZMod u)) h
      simpa only [mag,ZMod.coe_valMinAbs,Int.cast_natCast,Int.cast_neg] using hh
  have ha := weight_small (p:=u) hn x.natAbs_valMinAbs_le
  have heq : weight x=weight (mag x:ZMod u) := by
    rcases he with h|h
    · exact congrArg weight h
    · exact (congrArg weight h).trans (ThetaFourier.weight_neg _)
  rw [heq]
  apply ha.trans
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hn)
  linarith only [Nat.cast_nonneg (α:=ℝ) (mag x)]

def start (p a : ℕ) : ZMod u := ((2*a+1:ℕ):ZMod u)*(p:ZMod u)⁻¹

def oscillation (p a n : ℕ) (t : ZMod u) :=
  coefficient t*ZMod.stdAddChar (start p a*t)*series n (2*t*(p:ZMod u)⁻¹)

theorem nondiv_parity (hu : u%2=1) {p : ℕ} (hc : p.Coprime u) (v : ℕ) :
    (nondivSign p u v:ℝ)=parity ((v:ZMod u)*(p:ZMod u)⁻¹) := by
  let x := (v:ZMod u)*(p:ZMod u)⁻¹
  have hz : x=0 ↔ u∣v := by
    constructor
    · intro h
      have hh := congrArg (fun z : ZMod u => z*p) h
      rw [show x*(p:ZMod u)=(v:ZMod u) by dsimp [x];rw [mul_assoc,mul_comm ((p:ZMod u)⁻¹),ZMod.coe_mul_inv_eq_one p hc,mul_one],zero_mul] at hh
      exact (ZMod.natCast_eq_zero_iff v u).mp hh
    · intro h;dsimp [x];rw [(ZMod.natCast_eq_zero_iff v u).mpr h,zero_mul]
  by_cases h : u∣v
  · change (nondivSign p u v:ℝ)=parity x
    simp [nondivSign,h,hz.mpr h,parity]
  · have hx := x.val_lt
    simp only [nondivSign,if_neg h,ThetaCotangentTriangle.reciprocalSign]
    change ((if x.val%2=1 then (1:ℤ) else -1 : ℤ):ℝ)=parity x
    simp only [parity,ThetaFourier.odds,mem_filter,mem_univ,true_and,ZMod.neg_val,if_neg (fun he => h (hz.mp he))]
    by_cases ho : x.val%2=1
    · simp [ho,show (u-x.val)%2≠1 by omega]
    · simp [ho,show (u-x.val)%2=1 by omega]

theorem exact_row (hu : u%2=1) {p : ℕ} (hc : p.Coprime u) (a n : ℕ) :
    (u:ℂ)*∑ i∈range n,(nondivSign p u (2*(a+i)+1):ℂ) =
      ∑ t∈univ.erase (0:ZMod u),oscillation p a n t := by
  let z := fun i : ℕ => ((2*(a+i)+1:ℕ):ZMod u)*(p:ZMod u)⁻¹
  have hbit (i : ℕ) : (nondivSign p u (2*(a+i)+1):ℂ)=(parity (z i):ℂ) := by
    exact_mod_cast nondiv_parity hu hc (2*(a+i)+1)
  simp_rw [hbit,mul_sum,←ThetaParityNumeratorEnergy.inversion]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  unfold oscillation series
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (coefficient t) _ _,←AddChar.map_add_eq_mul]
  congr 2
  dsimp [z,start]
  push_cast
  ring

def freqCost (p u : ℕ) [NeZero u] := ∑ t∈univ.erase (0:ZMod u),
  1/((mag (2*t):ℝ)*(mag (2*t*(p:ZMod u)⁻¹):ℝ))

theorem row_le (hu : u%2=1) {p : ℕ} (hc : p.Coprime u) (a n : ℕ) :
    |∑ i∈range n,(nondivSign p u (2*(a+i)+1):ℝ)|≤2*(u:ℝ)*freqCost p u := by
  have hu' : 0<(u:ℝ) := by exact_mod_cast NeZero.pos u
  obtain ⟨two,htwo⟩ := ThetaFourier.two_unit (p:=u) hu
  have hnorm (t : ZMod u) (ht : t∈univ.erase 0) :
      ‖oscillation p a n t‖ ≤ 2*(u:ℝ)^2*(1/((mag (2*t):ℝ)*(mag (2*t*(p:ZMod u)⁻¹):ℝ))) := by
    have ht' := (mem_erase.mp ht).1
    have hz : 2*t≠0 := by rw [←htwo];simpa using ht'
    have hz' : 2*t*(p:ZMod u)⁻¹≠0 := by
      intro h
      apply hz
      have hh := congrArg (fun z : ZMod u => z*(p:ZMod u)) h
      simpa only [mul_assoc,mul_comm ((p:ZMod u)⁻¹) (p:ZMod u),ZMod.coe_mul_inv_eq_one p hc,mul_one,zero_mul] using hh
    have h₁ := amp_le_weight (p:=u) hu (t:=-t) (by simpa using hz)
    rw [mul_neg,ThetaFourier.weight_neg] at h₁
    have h₂ := amp_le_weight hu hz
    have h₃ := series_le_weight n hz'
    have hcoeff : ‖coefficient t‖ ≤ 2*((u:ℝ)/mag (2*t)) := by
      apply (norm_sub_le ..).trans
      linarith only [h₁,h₂,weight_mag hz]
    unfold oscillation
    have hc₁ (x : ZMod u) : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _
    simp only [norm_mul,hc₁,mul_one]
    apply (mul_le_mul hcoeff (h₃.trans (weight_mag hz')) (norm_nonneg _) (by positivity)).trans_eq
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hrow := exact_row hu hc a n
  have hnrm := congrArg norm hrow
  rw [show (∑ i∈range n,(nondivSign p u (2*(a+i)+1):ℂ))=(∑ i∈range n,(nondivSign p u (2*(a+i)+1):ℝ):ℝ) by push_cast;rfl,
    norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at hnrm
  have hsum := (norm_sum_le _ _).trans (sum_le_sum hnorm)
  rw [←mul_sum,←hnrm] at hsum
  apply (mul_le_mul_iff_right₀ hu').mp
  change (u:ℝ)*|_|≤u*(2*u*freqCost p u)
  change _≤2*(u:ℝ)^2*freqCost p u at hsum
  linarith only [hsum]
#print axioms exact_row
#print axioms row_le
end
end Arxiv.«2501.03234».ThetaReciprocalRowTransform
