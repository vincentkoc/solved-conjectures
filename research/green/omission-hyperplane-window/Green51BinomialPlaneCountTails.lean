import Green51BinomialPlaneWindow
import Green51IndependentMarkVariance

/-! # Count deviations on either side of a hyperplane threshold -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw
open scoped Classical

theorem binomial_lower {q g : ℝ} (lo : 0≤q) (hi : q≤1) (pos : 0<g) (n k : ℕ)
    (gap : (sites n).card*q+g≤k) :
    1-(sites n).card*q/g^2≤below q n k := by
  let m := ((sites n).card:ℝ)*q
  have nn : 0≤ m := mul_nonneg (Nat.cast_nonneg _) lo
  have v := count_tail lo hi (sites n) pos
  have cmp : prob q (sites n) (fun D => ¬D.card<k)≤
      prob q (sites n) (fun D => g≤|(D.card:ℝ)-m|) := by
    apply prob_mono lo hi
    intro D _ hc
    have hd : (k:ℝ)≤D.card := by exact_mod_cast Nat.le_of_not_gt hc
    change m+g≤k at gap
    exact (show g≤(D.card:ℝ)-m by linarith).trans (le_abs_self _)
  have small : m*(1-q)/g^2≤ m/g^2 := by gcongr; nlinarith [mul_nonneg nn lo]
  rw [prob_not] at cmp
  change 1-below q n k≤_ at cmp
  change prob q (sites n) (fun D => g≤|(D.card:ℝ)-m|)≤ m*(1-q)/g^2 at v
  change 1-m/g^2≤_
  linarith

theorem binomial_upper {q g : ℝ} (lo : 0≤q) (hi : q≤1) (pos : 0<g) (n k : ℕ)
    (gap : (k:ℝ)+g≤(sites n).card*q) :
    below q n k≤(sites n).card*q/g^2 := by
  let m := ((sites n).card:ℝ)*q
  have nn : 0≤ m := mul_nonneg (Nat.cast_nonneg _) lo
  have v := count_tail lo hi (sites n) pos
  have cmp : below q n k≤prob q (sites n) (fun D => g≤|(D.card:ℝ)-m|) := by
    apply prob_mono lo hi
    intro D _ hc
    have hd : (D.card:ℝ)<k := by exact_mod_cast hc
    change (k:ℝ)+g≤ m at gap
    exact (show g≤-((D.card:ℝ)-m) by linarith).trans (neg_le_abs _)
  have small : m*(1-q)/g^2≤ m/g^2 := by gcongr; nlinarith [mul_nonneg nn lo]
  exact (cmp.trans v).trans small

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.binomial_lower
#print axioms Green51OmissionHyperplaneWindow.binomial_upper
