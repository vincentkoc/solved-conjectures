import Green51HalfSizeExceptions
import Green51TwoTermHyperplaneCount

/-! # The remainder at the largest attainable outside size -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51HyperplaneAsymptotic Green51ProfileLaws Filter Finset
open scoped Classical Topology

noncomputable def topCount (n : ℕ) := (selected (Half n) {4*scale n}).card
def mainTerm (q : ℕ) := (8*q-1)*2^(4*q)
def pairTerm (q : ℕ) := (8*q-1).choose 2 * 2^(2*q)
noncomputable def topRemainder (n : ℕ) := topCount n + pairTerm (scale n) - mainTerm (scale n)

theorem top_expansion (n : ℕ) :
    topCount n + pairTerm (scale n) = mainTerm (scale n) + topRemainder n ∧
    topRemainder n ≤ (8*scale n-1).choose 3 * 2^(scale n) := by
  obtain ⟨h₁,h₂⟩ := half_size_count (scale n) (half_size n)
  change mainTerm (scale n) ≤ topCount n + pairTerm (scale n) at h₁
  change topCount n + pairTerm (scale n) ≤ mainTerm (scale n) + _ at h₂
  unfold topRemainder
  omega

theorem top_remainder_limit :
    Tendsto (fun n => (topRemainder n : ℝ) / 4^(scale n)) atTop (𝓝 0) := by
  have grow : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1:ℝ)/2<1)).comp grow
  have major : Tendsto (fun n => (8:ℝ)^3 * ((scale n:ℝ)^3 * (1/2:ℝ)^scale n)) atTop (𝓝 0) := by
    simpa using lim.const_mul ((8:ℝ)^3)
  apply squeeze_zero (fun n => by positivity) _ major
  intro n
  let q := scale n
  have a : topRemainder n ≤ (8*q)^3 * 2^q := by
    apply (top_expansion n).2.trans
    apply Nat.mul_le_mul_right
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have h : (topRemainder n:ℝ) ≤ (8*(q:ℝ))^3 * (2:ℝ)^q := by exact_mod_cast a
  change (topRemainder n:ℝ)/4^q ≤ 8^3*((q:ℝ)^3*(1/2)^q)
  calc
    _ ≤ (8*(q:ℝ))^3*2^q/4^q := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_div_assoc,←div_pow,show (2:ℝ)/4=1/2 by norm_num]; ring

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.topCount
#print axioms Green51DirectionProfiles.mainTerm
#print axioms Green51DirectionProfiles.pairTerm
#print axioms Green51DirectionProfiles.topRemainder
#print axioms Green51DirectionProfiles.top_expansion
#print axioms Green51DirectionProfiles.top_remainder_limit
