import ThetaAspectPrecision
import ThetaTriangleAspectScale
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Natural-number cutoffs for a computable geometric witness. -/
namespace Arxiv.«2501.03234».ThetaAspectNaturalCutoffs
open Real ThetaReciprocalCutoff ThetaTriangleAspectScale

def radius (p r n : ℕ) := (Nat.nthRoot n (p^r)+1)/2

theorem radius_eq (p r : ℕ) {n : ℕ} (hn : 0<n) : radius p r n=cutoff p ((r:ℝ)/n) := by
  let x := (p:ℝ)^((r:ℝ)/n)
  have hx : 0≤x := by dsimp [x];positivity
  have hn' : (n:ℝ)≠0 := (Nat.cast_pos.mpr hn).ne'
  have hpow : x^n=(p:ℝ)^r := by
    dsimp [x]
    rw [←rpow_mul_natCast (Nat.cast_nonneg (α:=ℝ) p),div_mul_cancel₀ _ hn',rpow_natCast]
  have hlow := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) ⌊x⌋₊) (Nat.floor_le hx) n
  have hhigh := pow_lt_pow_left₀ (Nat.lt_floor_add_one x) hx hn.ne'
  rw [hpow] at hlow hhigh
  have hl : ⌊x⌋₊^n≤p^r := by exact_mod_cast hlow
  have hh : p^r<(⌊x⌋₊+1)^n := by exact_mod_cast hhigh
  unfold radius cutoff
  rw [Nat.nthRoot_eq_of_le_of_lt hl hh]

def exponent (p : ℕ) := (Nat.log 2 p).sqrt/32
def aspect (p : ℕ) := 2^exponent p

theorem aspect_pos (p : ℕ) : 0<aspect p := pow_pos (by decide) _

theorem aspect_le {p : ℕ} (hp : 0<p) : log (aspect p:ℝ)≤(1/32)*root p := by
  have hs : 32*exponent p≤(Nat.log 2 p).sqrt := by unfold exponent;omega
  have hh : (32*exponent p)^2≤Nat.log 2 p :=
    (Nat.pow_le_pow_left hs 2).trans (Nat.sqrt_le' _)
  have hn : (2:ℕ)^((32*exponent p)^2)≤p :=
    (Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_log_le_self 2 hp.ne')
  have hl := log_le_log (show 0<(2:ℝ)^((32*exponent p)^2) by positivity)
    (show (2:ℝ)^((32*exponent p)^2)≤p by exact_mod_cast hn)
  rw [log_pow] at hl
  push_cast at hl
  have hz : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have hone : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hsq : (log (2:ℝ))^2≤log 2 := by nlinarith only [mul_le_mul_of_nonneg_left hone hz]
  have hprod := mul_le_mul_of_nonneg_left hsq (sq_nonneg (32*(exponent p:ℝ)))
  have h₂ := le_sqrt_of_sq_le (show (32*(exponent p:ℝ)*log 2)^2≤log (p:ℝ) by nlinarith only [hl,hprod])
  unfold aspect root
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  linarith only [h₂]

theorem aspect_lower {p m : ℕ} (hp : 0<p) (h : 2^((32*m)^2)≤p) : 2^m≤aspect p := by
  have hlog := (Nat.le_log_iff_pow_le (by decide : 1<2) hp.ne').mpr h
  have hs := Nat.le_sqrt'.mpr hlog
  apply Nat.pow_le_pow_right (by decide : 0<2)
  change m≤(Nat.log 2 p).sqrt/32
  omega

#print axioms aspect_lower
#print axioms radius_eq
#print axioms aspect_le
end Arxiv.«2501.03234».ThetaAspectNaturalCutoffs
