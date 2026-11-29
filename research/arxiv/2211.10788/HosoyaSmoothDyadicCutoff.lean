import HosoyaSmoothRankinEstimate

/-! Smooth integer counts on dyadic scales with a cutoff chosen independently of the sample. -/
namespace Arxiv.«2211.10788».SelfDivisorCounts
open Finset Real IndexDivisors
noncomputable section

theorem smooth_card_dyadic {t X : ℕ} (base : 2 ≤ t) (large : 2^(t*t) ≤ X)
    (S : Finset ℕ) (smooth : ∀ n∈S,n∈(2^t+1).smoothNumbers) (size : ∀ n∈S,n ≤ X) :
    (S.card:ℝ) ≤ (X:ℝ)/2^t*(smoothEuler (2^t))^8 := by
  have tp : (0:ℝ)<t := by exact_mod_cast (by omega : 0<t)
  have hi : (2:ℝ)≤t := by exact_mod_cast base
  have xp : (0:ℝ)<X := by exact_mod_cast lt_of_lt_of_le (by positivity : 0<2^(t*t)) large
  let s : ℝ := 1-(t:ℝ)⁻¹
  have half : (1:ℝ)/2 ≤ s := by
    have small : (t:ℝ)⁻¹ ≤ 1/2 := by rw [inv_le_iff_one_le_mul₀ tp];linarith
    dsimp [s];linarith
  have step {q : ℕ} (hq : q ∈ (2^t).primesLE) : (q:ℝ)^(-s) ≤ 3/4 ∧ (q:ℝ)^(-s) ≤ 2/q := by
    obtain ⟨bound,pr⟩ := Nat.mem_primesLE.mp hq
    have qp : (0:ℝ)<q := by exact_mod_cast pr.pos
    have two : (2:ℝ)≤q := by exact_mod_cast pr.two_le
    have qbound : (q:ℝ)≤(2:ℝ)^t := by exact_mod_cast bound
    have root : (q:ℝ)^(t:ℝ)⁻¹ ≤ 2 :=
      (rpow_le_rpow qp.le qbound (inv_nonneg.mpr tp.le)).trans_eq (pow_rpow_inv_natCast (by norm_num) (by omega))
    have ratio : (q:ℝ)^(-s) ≤ 2/q := by
      rw [show -s=(t:ℝ)⁻¹-1 by dsimp [s];ring,rpow_sub qp,rpow_one]
      exact div_le_div_of_nonneg_right root qp.le
    have small : (q:ℝ)^(-s) ≤ (2:ℝ)^(-(1/2:ℝ)) :=
      (rpow_le_rpow_of_nonpos (by norm_num) two (by linarith)).trans
      (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),←sqrt_eq_rpow] at small
    have rt : (4:ℝ)/3 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact ⟨small.trans (by rw [inv_le_iff_one_le_mul₀ (by positivity : 0<Real.sqrt 2)];linarith),ratio⟩
  have est := rankin_card_bound (by linarith : 0<s) S smooth size fun _ h => step h
  have l : ((2:ℝ)^t)^t ≤ X := by rw [←pow_mul];exact_mod_cast large
  have root : (2:ℝ)^t ≤ (X:ℝ)^(t:ℝ)⁻¹ := by
    simpa only [pow_rpow_inv_natCast (by positivity : 0 ≤ (2:ℝ)^t) (by omega : t≠0)] using
      rpow_le_rpow (by positivity : 0 ≤ ((2:ℝ)^t)^t) l (inv_nonneg.mpr tp.le)
  have gain : (X:ℝ)^s ≤ X/2^t := by
    dsimp [s];rw [rpow_sub xp,rpow_one]
    exact div_le_div_of_nonneg_left xp.le (by positivity) root
  exact est.trans (mul_le_mul_of_nonneg_right gain (by positivity))

#print axioms smooth_card_dyadic
end
end Arxiv.«2211.10788».SelfDivisorCounts
