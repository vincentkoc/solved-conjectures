import Green51EmptyGraphBound
import Green51GraphTrialTransport

/-! # Two finite bounds for missing an affine flat at a prescribed number of draws -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Green53BasisHoles
open scoped Classical

noncomputable def iid (n r k : ℕ) : ℝ :=
  ((univ.filter (fun a : Fin k → Cube (n+r) => avoidsFlat r (univ.image a))).card:ℝ)/pop n r k

theorem iid_upper (n r k : ℕ) :
    iid n r k ≤ (2:ℝ)^(r*(r+1))*graphMean n r k := by
  unfold iid
  apply (div_le_iff₀ (show 0< pop n r k by unfold pop;positivity)).mpr
  apply (upper_iid n r k).trans_eq
  unfold pop graphMean clear
  rw [mul_pow,show r*(n+r)=r*n+r*r by ring,show r*(r+1)=r*r+r by ring,pow_add,pow_add]
  ring

theorem iid_lower (n k : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean n r k) :
    1-iid n r k ≤ (r:ℝ)*(2:ℝ)^(r*r)/(graphMean n r k)^(1/(r:ℝ)) := by
  let P := fun a : Fin k → Cube (n+r) => avoidsFlat r (univ.image a)
  have counts := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s:=univ) P)
  push_cast at counts
  have total : (Fintype.card (Fin k → Cube (n+r)):ℝ)=pop n r k := by
    simp [Cube,pop,Fintype.card_fun,ZMod.card]
  rw [card_univ,total] at counts
  have positive : 0< pop n r k := by unfold pop;positivity
  have split : 1-iid n r k=((univ.filter (fun a => ¬P a)).card:ℝ)/pop n r k := by
    unfold iid
    rw [eq_div_iff positive.ne',sub_mul,one_mul,div_mul_cancel₀ _ positive.ne']
    linarith
  have bound := empty_bound n k hr large
  rw [sample_count] at bound
  rw [split]
  exact (div_le_div_of_nonneg_right (show ((univ.filter (fun a => ¬P a)).card:ℝ)≤_ by exact_mod_cast failed_count n r k) positive.le).trans bound

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.iid_upper
#print axioms Green51FixedCodimensionFlats.iid_lower
