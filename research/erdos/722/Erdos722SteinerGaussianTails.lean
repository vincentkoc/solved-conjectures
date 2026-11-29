import Erdos722SteinerParityBoxSums
import Erdos722SteinerSubgroupParityLaw

/-! # Coordinate bounds for the omitted part of the parity series -/

namespace Erdos722.SlopeLimit
open Finset Real
noncomputable section

def gaussWeight (i : ℕ) := powTwo (-((i:ℝ)^2/4))

def geo (i : ℕ) := (7/8:ℝ)^i

def large (i : ℕ) := if 10 ≤ i then (1/2:ℝ)^(i+15) else 0

theorem gauss_le_geo (i : ℕ) : gaussWeight i≤geo i := by
  have sq : (i:ℝ)≤(i:ℝ)^2 := by
    cases i with
    | zero => norm_num
    | succ i => push_cast; nlinarith [sq_nonneg (i:ℝ)]
  have cap : decay≤7/8 := by
    by_contra! no
    have lt := pow_lt_pow_left₀ no (by norm_num : (0:ℝ)≤7/8) (by decide : 4≠0)
    have eq : decay^4=1/2 := by
      rw [decay,←powTwo_neg_mul_nat (1/4) 4,show (1/4:ℝ)*(4:ℕ)=1 by norm_num]
      simpa using powTwo_neg_nat 1
    rw [eq] at lt
    norm_num at lt
  calc gaussWeight i ≤ powTwo (-((1/4:ℝ)*i)) := powTwo_mono (by linarith)
       _ = decay^i := powTwo_neg_mul_nat _ _
       _ ≤ _ := pow_le_pow_left₀ decay_bounds.1.le cap i

theorem gauss_le_large {i : ℕ} (big : 10 ≤ i) : gaussWeight i≤large i := by
  have bound : (10:ℝ)≤ i := by exact_mod_cast big
  have sq : (i:ℝ)+15≤(i:ℝ)^2/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr bound) (show 0≤(i:ℝ)+6 by positivity)]
  rw [large,if_pos big]
  calc gaussWeight i ≤ powTwo (-((i+15:ℕ):ℝ)) := powTwo_mono (by push_cast;linarith)
       _ = _ := by rw [powTwo_neg_nat,div_pow,one_pow]

theorem summand_gaussian (e u v w : ℕ) : summand e u v w≤64*(gaussWeight u*(gaussWeight v*gaussWeight w)) := by
  have pu := (phi_bounds u).1
  have pv := (phi_bounds v).1
  have pw := (phi_bounds w).1
  unfold summand limitWeight
  by_cases ok : (u+v+w)%2=e%2
  · simp [ok]
    apply (div_le_iff₀ (by positivity)).2
    have sizes : (1/4:ℝ)^3≤phi u*phi v*phi w := by
      rw [show (1/4:ℝ)^3=1/4*(1/4)*(1/4) by norm_num]
      gcongr <;> first | positivity | exact phi_lower _
    have le := powTwo_mono (show -(axisLoss u v w/4)≤-((u:ℝ)^2/4)+(-((v:ℝ)^2/4)+-((w:ℝ)^2/4)) by
      linarith [axisLoss_ge (u:ℝ) v w])
    simp only [powTwo_add] at le
    have pos : 0≤gaussWeight u*(gaussWeight v*gaussWeight w) :=
      mul_nonneg (powTwo_pos _).le (mul_nonneg (powTwo_pos _).le (powTwo_pos _).le)
    change powTwo _≤gaussWeight u*(gaussWeight v*gaussWeight w) at le
    nlinarith [mul_le_mul_of_nonneg_right sizes pos]
  · simp only [ok,and_false,if_false]
    exact mul_nonneg (by norm_num) (mul_nonneg (powTwo_pos _).le (mul_nonneg (powTwo_pos _).le (powTwo_pos _).le))

#print axioms summand_gaussian
end
end Erdos722.SlopeLimit