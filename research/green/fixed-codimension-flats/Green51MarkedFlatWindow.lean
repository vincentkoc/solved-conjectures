import Green51OrderedMarkMixtures
import Green51FlatCountCutoffs
import Green51FlatWindowTails

/-! # The finite count window for independent marks on the punctured cube -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles Real Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow
open scoped Classical

theorem marked_bounds (n t : ℕ) {r : ℕ} (hr : 0< r) (space : t≤⌊slope r*n⌋₊)
    {q : ℝ} (lo : 0≤ q) (hi : q≤1) :
    let T := (univ : Finset (Cube (n+r))).erase 0
    let m := (T.card:ℝ)*q
    let e := (m*(1-q)+m^2)/(2:ℝ)^(n+r)
    prob q T (fun D => D.card< lowerIndex n r t)-lowerLoss r t-e≤ prob q T (avoidsFlat r) ∧
    prob q T (avoidsFlat r)≤ prob q T (fun D => D.card< upperIndex n r t)+upperLoss r t+e := by
  intro T m e
  have b := below_mean hr space
  have one : 1≤ exp ((t:ℝ)*(-log (clear r))) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg t) (neg_nonneg.mpr (log_clear_neg hr).le))
  obtain ⟨a,c⟩ := iid_count_bounds n hr (lowerIndex n r t) (upperIndex n r t) (one.trans b) lo hi T
  have l := div_le_div_of_nonneg_left (show (0:ℝ)≤ r*2^(r*r) by positivity)
    (rpow_pos_of_pos (exp_pos ((t:ℝ)*(-log (clear r)))) (1/(r:ℝ)))
    (rpow_le_rpow (exp_pos _).le b (by positivity : (0:ℝ)≤1/r))
  have u := mul_le_mul_of_nonneg_left (above_mean n t hr) (show (0:ℝ)≤2^(r*(r+1)) by positivity)
  have E : |prob q T (avoidsFlat r)-expect q T (fun D => ordered (n+r) r D.card)|≤ e := mixture_error (n+r) r lo hi
  dsimp only [lowerLoss,upperLoss]
  constructor <;> linarith [(abs_le.mp E).1,(abs_le.mp E).2]

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.marked_bounds
