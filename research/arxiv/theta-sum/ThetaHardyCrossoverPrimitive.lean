import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.Harmonic.Defs

/-! A primitive of the binomially weighted harmonic density, normalized at the first odd integer. -/
noncomputable section
open Filter Topology Finset Real Set
namespace Arxiv.«2501.03234».ThetaHardyCrossoverPrimitive

def density (k : ℕ) (d x : ℝ) := (1-(1-x^(-d))^k)/x
def primitive (k : ℕ) (d x : ℝ) := ∑ j∈range k,(1-x^(-d))^(j+1)/((↑(j+1):ℝ)*d)

theorem derivative (k : ℕ) {d x : ℝ} (hd : 0<d) (hx : 0<x) :
    HasDerivAt (primitive k d) (density k d x) x := by
  induction k with
  | zero =>
    rw [show primitive 0 d=(fun _ : ℝ => 0) by funext z;simp [primitive],show density 0 d x=0 by simp [density]]
    exact hasDerivAt_const x 0
  | succ k ih =>
    have D := (((Real.hasDerivAt_rpow_const (x:=x) (p:= -d) (Or.inl hx.ne')).const_sub 1).pow (k+1)).div_const ((↑(k+1):ℝ)*d)
    have h := ih.add D
    have f : primitive (k+1) d=(fun z => primitive k d z+(1-z^(-d))^(k+1)/((↑(k+1):ℝ)*d)) := by
      funext z;exact sum_range_succ ..
    rw [f]
    apply h.congr_deriv
    unfold density
    rw [rpow_sub_one hx.ne']
    simp only [Nat.add_one_sub_one,pow_succ]
    field_simp
    ring

theorem antitone (k : ℕ) {d : ℝ} (hd : 0<d) : AntitoneOn (density k d) (Ici 1) := by
  intro x hx y hy h
  change 1≤x at hx
  change 1≤y at hy
  have xp : 0<x := zero_lt_one.trans_le hx
  have yp : 0<y := zero_lt_one.trans_le hy
  have a : x^(-d)≤1 := rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hd.le)
  have b : y^(-d)≤x^(-d) := rpow_le_rpow_of_nonpos xp h (neg_nonpos.mpr hd.le)
  have c : 1-y^(-d)≤1 := sub_le_self _ (rpow_nonneg yp.le _)
  have e := pow_le_pow_left₀ (sub_nonneg.mpr a) (sub_le_sub_left b 1) k
  have n := sub_nonneg.mpr (pow_le_one₀ (by linarith : 0≤1-y^(-d)) c (n:=k))
  unfold density
  exact (div_le_div_of_nonneg_left n xp h).trans (div_le_div_of_nonneg_right (sub_le_sub_left e 1) xp.le)

lemma at_one (k : ℕ) (d : ℝ) : primitive k d 1=0 := by simp [primitive]

theorem at_infty (k : ℕ) {d : ℝ} (hd : 0<d) :
    Tendsto (primitive k d) atTop (𝓝 ((harmonic k:ℝ)/d)) := by
  have h := (tendsto_rpow_neg_atTop hd).const_sub 1
  have t := tendsto_finsetSum (range k) (fun j _ => (h.pow (j+1)).div_const ((↑(j+1):ℝ)*d))
  have e : (∑ j∈range k,(1-(0:ℝ))^(j+1)/((↑(j+1):ℝ)*d))=(harmonic k:ℝ)/d := by
    simp [harmonic,div_eq_mul_inv,mul_comm,mul_sum]
  exact e ▸ t

#print axioms derivative
#print axioms antitone
#print axioms at_infty
end Arxiv.«2501.03234».ThetaHardyCrossoverPrimitive
