import Erdos722CenteredPermutationTail
import Erdos722LogarithmicMomentRank

/-! A logarithmically growing exponential tilt paid by the family-size parameter. -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

def varianceRank (d a : ℕ) := Nat.log 2 (a*d)
def varianceTilt (q d a : ℕ) : ℝ := varianceRank d a/(8*(q:ℝ))
def centeredError (q d a : ℕ) : ℝ := 16384*(a:ℝ)*d/(varianceRank d a*(q:ℝ))

theorem variance_rank_pos {a d : ℕ} (ha : 1≤a) (hd : 2≤d) : 0<varianceRank d a := by
  have h : 2≤a*d := hd.trans (by simpa using Nat.mul_le_mul_right d ha)
  exact Nat.log_pos (by decide) h

theorem tilted_exponential_price (h : ℕ) : (h:ℝ)^2*exp (h/8)≤64*(2:ℝ)^h := by
  have tp : (0:ℝ)≤h/8 := by positivity
  have b : (h:ℝ)/8≤exp (h/8) := by linarith only [add_one_le_exp ((h:ℝ)/8)]
  have sq := pow_le_pow_left₀ tp b 2
  have eq : exp ((h:ℝ)/8)^2*exp (h/8)=exp ((h:ℝ)*(3/8)) := by
    rw [←exp_nat_mul,←exp_add]
    congr 1
    push_cast
    ring
  have price := mul_le_mul_of_nonneg_right sq (exp_pos ((h:ℝ)/8)).le
  rw [eq,exp_nat_mul] at price
  have e : exp (3/8:ℝ)≤2 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have power := pow_le_pow_left₀ (exp_pos (3/8:ℝ)).le e h
  linarith only [price,power]

theorem calibrated_centered_tilt {d a q : ℕ} (ha : 1≤a) (hd : 2≤d) (hq : 0<q) :
    1536*(a:ℝ)*d/(q:ℝ)^2 ≤ varianceTilt q d a*centeredError q d a-
      (varianceTilt q d a)^2*exp (varianceRank d a/8)*2 := by
  let h := varianceRank d a
  have hr : 0<(h:ℝ) := by exact_mod_cast variance_rank_pos ha hd
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have ad : 0<a*d := Nat.mul_pos (by omega) (by omega)
  have budget : (2:ℝ)^h≤(a:ℝ)*d := by
    exact_mod_cast Nat.pow_log_le_self 2 ad.ne'
  have price := (tilted_exponential_price h).trans (mul_le_mul_of_nonneg_left budget (by norm_num))
  have prod : varianceTilt q d a*centeredError q d a=2048*(a:ℝ)*d/(q:ℝ)^2 := by
    change ((h:ℝ)/(8*q))*(16384*(a:ℝ)*d/(h*q))=_
    field_simp
    ring
  rw [prod]
  change _≤_-((h:ℝ)/(8*q))^2*exp (h/8)*2
  field_simp
  nlinarith only [price,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) d)]

#print axioms varianceRank
#print axioms varianceTilt
#print axioms centeredError
#print axioms variance_rank_pos
#print axioms tilted_exponential_price
#print axioms calibrated_centered_tilt
end
end Erdos722.BlockRefinements
