import Green51FlatAvoidanceCounts

/-! # First-moment upper tail for distinct affine flats -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical

theorem scaled_markov {W : Type*} [Fintype W] (z : W → ℕ) {w : ℝ} :
    ((univ.filter (fun a : W => w≤2*(z a:ℝ))).card:ℝ)*w≤2*∑ a : W,(z a:ℝ) := by
  have h : ∑ a : W,(if w≤2*(z a:ℝ) then w else 0)≤∑ a : W,2*(z a:ℝ) := by
    apply sum_le_sum
    intro a _
    by_cases h : w≤2*(z a:ℝ)
    · simpa only [if_pos h] using h
    · simp [h]
  rw [←sum_filter,←mul_sum] at h
  simpa [nsmul_eq_mul] using h

theorem upper_fraction (n r k : ℕ) (t : ℝ) :
    ((univ.filter (fun a : Fin k → Cube (n+r) =>
      Real.exp t*max 1 (graphMean n r k)≤2*(tally r (univ.image a):ℝ))).card:ℝ)/pop n r k≤
      2*(2:ℝ)^(r*(r+1))/Real.exp t := by
  let H := (univ.filter (fun a : Fin k → Cube (n+r) =>
      Real.exp t*max 1 (graphMean n r k)≤2*(tally r (univ.image a):ℝ))).card
  let s := graphMean n r k
  let C := (2:ℝ)^(r*(r+1))
  have h : (H:ℝ)*(Real.exp t*max 1 s)≤2*(pop n r k*(C*s)) :=
    (scaled_markov (fun a : Fin k → Cube (n+r) => tally r (univ.image a))).trans
      (mul_le_mul_of_nonneg_left (first_upper n r k) (by norm_num))
  have pos : 0< max 1 s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have poppos : 0< pop n r k := by unfold pop;positivity
  change (H:ℝ)/pop n r k≤2*C/Real.exp t
  apply (div_le_div_iff₀ poppos (Real.exp_pos t)).mpr
  apply le_of_mul_le_mul_right _ pos
  have b := mul_le_mul_of_nonneg_left (le_max_right 1 s) (show 0≤2*pop n r k*C by dsimp [C];positivity)
  nlinarith only [h,b]

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.scaled_markov
#print axioms Green51FlatMultiplicityLaw.upper_fraction
