import Green53QuotientRarePairs
import Green53SurjectivePairColumns

/-! # The finite upper bound for failure of all quotient trials -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]

noncomputable def prefactor (M : ℕ) : ℝ := ((M:ℝ)-2)/((M:ℝ)-1)^2

noncomputable def pair_rate (K M h : ℕ) : ℝ :=
  ((h:ℝ)/M)*(overlap_probability M h/(baseline M)^2)^K

noncomputable def term (K d l : ℕ) (H : Submodule F W) : ℝ :=
  let M := Fintype.card W
  let h := Fintype.card H
  if H=⊤ then 0 else
    ((overlap_probability M h^d)^K/((prefactor M*baseline M^d)^K)^2)*(pair_rate K M h)^l

theorem no_trial_bound (K d l : ℕ) (a : W) (big : 3≤Fintype.card W) (len : 2≤l+d) :
    no_trial K (l+d) l a≤∑ H : Submodule F W,term K d l H := by
  classical
  let M := Fintype.card W
  let p := baseline M
  let c := prefactor M
  let L := (M:ℝ)^l*(c*p^(l+d))^K
  have large : (3:ℝ)≤M := by exact_mod_cast big
  have Mp : (0:ℝ)<M := by linarith
  have pp : 0<p := div_pos (by linarith : 0<(M:ℝ)-1) Mp
  have cp : 0<c := div_pos (by linarith) (sq_pos_of_pos (by linarith : 0<(M:ℝ)-1))
  have Lpos : 0<L := by dsimp [L]; positivity
  have size : L≤(M:ℝ)^l*(mass (word_ok (n:=l+d) a))^K :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤c*p^(l+d))
      (word_mass_lower (l+d) len a big) K) (by positivity)
  have v := finite_variance K (l+d) l a (by omega)
  have scaled := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Lpos.le size 2)
    (show 0≤no_trial K (l+d) l a from mass_nonneg _)
  apply le_trans ((le_div_iff₀ (sq_pos_of_pos Lpos)).mpr (scaled.trans v))
  rw [mul_sum,sum_div]
  apply sum_le_sum
  intro H _
  by_cases top : H=⊤
  · simp [class_budget,term,top]
  · apply le_of_eq
    simp only [class_budget,term,if_neg top]
    exact term_normalization (M:ℝ) (Fintype.card H:ℝ) p
      (overlap_probability M (Fintype.card H)) c Mp.ne' pp.ne' cp.ne' K l d

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.prefactor
#print axioms Green53MedianQuotientThreshold.pair_rate
#print axioms Green53MedianQuotientThreshold.term
#print axioms Green53MedianQuotientThreshold.no_trial_bound
