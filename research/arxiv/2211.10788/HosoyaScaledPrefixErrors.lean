import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Propagating signed prefix errors for a sparse residue table. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Real

theorem scaled_pair_bound {D A u v E : ℝ} (dn : 0 ≤ D) (an : 0 ≤ A)
    (x : |u| ≤ E) (y : |v| ≤ E) : |D*u-A*v| ≤ (D+A)*E := by
  calc _ ≤ |D*u|+|A*v| := abs_sub _ _
       _ = D*|u|+A*|v| := by rw [abs_mul,abs_mul,abs_of_nonneg dn,abs_of_nonneg an]
       _ ≤ D*E+A*E := add_le_add (mul_le_mul_of_nonneg_left x dn) (mul_le_mul_of_nonneg_left y an)
       _ = _ := by ring

theorem scaled_pair_change {D A u v s t E F : ℝ} (dn : 0 ≤ D) (an : 0 ≤ A)
    (x : |u-s| ≤ E) (y : |v-t| ≤ E) (main : |D*s-A*t| ≤ F) :
    |D*u-A*v| ≤ F+(D+A)*E := by
  have split : D*u-A*v=(D*s-A*t)+(D*(u-s)-A*(v-t)) := by ring
  rw [split]
  exact (abs_add_le _ _).trans (add_le_add main (scaled_pair_bound dn an x y))

theorem pay_prefix_errors {q D A K S L E : ℝ} (qn : 0≤q)
    (dc : D ≤ (q+1)^2) (ac : A ≤ (q+1)^2) (kn : 0≤K) (sn : 0≤S) (ln : 0≤L)
    (cap : (q+1)^3*((2*K+2)+1)*(S+1)*(1+L) ≤ E) :
    (D+A)*(K*S) ≤ E ∧ (D+A)*((S+1)*L) ≤ E := by
  have one : 1≤q+1 := by linarith
  have top : D+A ≤ 2*(q+1)^3 := by
    linarith only [dc,ac,pow_le_pow_right₀ one (by decide : 2≤3)]
  have c : (2*K)*(S+1) ≤ ((2*K+2)+1)*(S+1) := by gcongr; linarith
  have a : (2*K)*(S+1) ≤ ((2*K+2)+1)*(S+1)*(1+L) :=
    c.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have b : 2*L ≤ ((2*K+2)+1)*(1+L) := by
    nlinarith only [kn,ln,mul_nonneg kn ln]
  constructor
  · calc _ ≤ (2*(q+1)^3)*(K*S) := mul_le_mul_of_nonneg_right top (mul_nonneg kn sn)
         _ ≤ (q+1)^3*((2*K+2)+1)*(S+1)*(1+L) := by
           nlinarith only [mul_le_mul_of_nonneg_left a (pow_nonneg (by linarith : 0≤q+1) 3),
             mul_nonneg (pow_nonneg (by linarith : 0≤q+1) 3) kn]
         _ ≤ _ := cap
  · calc _ ≤ (2*(q+1)^3)*((S+1)*L) := mul_le_mul_of_nonneg_right top (by positivity)
         _ ≤ (q+1)^3*((2*K+2)+1)*(S+1)*(1+L) := by
           nlinarith only [mul_le_mul_of_nonneg_left b (by positivity : 0≤(q+1)^3*(S+1))]
         _ ≤ _ := cap

#print axioms pay_prefix_errors
end Arxiv.«2211.10788».PrimeRotation
