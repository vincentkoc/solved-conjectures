import ThetaPrefixInvariantIntervals
import ThetaPrefixNeutralBranch

/-! Weighted Lipschitz control of the signed transfer iterates. -/
noncomputable section
open Set Filter Finset Topology
namespace Arxiv.«2501.03234».ThetaPrefixWeightedRegularity
open ThetaPrefixInterlacing ThetaPrefixCellIntegral ThetaPrefixNeutralBranch
open ThetaPrefixInvariantIntervals

lemma density_unit (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : density k x ≤ 1 := by
  apply (density_le k hx).trans
  have h : 1 ≤ 1+(k : ℝ)*(1-x) := le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (sub_nonneg.mpr hx.2))
  have hp := (inv_le_one₀ (by linarith)).mpr h
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hp 2).trans_eq (one_pow 2)

private lemma weighted_diff (k : ℕ) {u v B : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1)
    (h : density k v - density k u ≤ B*length u v) :
    density k v*v^2-density k u*u^2 ≤ (B+2)*length u v := by
  have hm := (density_cone k).2 (show u ∈ Set.Icc (0:ℝ) 1 from ⟨hu,huv.trans hv.le⟩)
    (show v ∈ Set.Icc (0:ℝ) 1 from ⟨hu.trans huv,hv.le⟩) huv
  have hb := density_unit k ⟨hu,huv.trans hv.le⟩
  have hsq : v^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv.le) (show 0 ≤ 1+v by linarith)]
  have h1 := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hsq)
  have h2 := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (pow_le_pow_left₀ hu huv 2))
  have h3 := mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2-(v+u) by linarith)
  nlinarith only [h1,h2,h3,h,lower hu huv hv]

theorem increment (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    density k b-density k a ≤ (2*(k : ℝ))*length a b := by
  induction k generalizing a b with
  | zero => simp [density]
  | succ k ih =>
    let term (n : ℕ) (x : ℝ) := left (density k) n x - right (density k) n x
    have e (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
        Tendsto (fun N => ∑ n ∈ range N, term n x) atTop (𝓝 (density (k+1) x)) := by
      obtain ⟨hl,hr⟩ := sums (density_cone k) hx
      exact (hl.sub hr).hasSum.tendsto_sum_nat
    have hlim := (e b ⟨ha.trans hab,hb.le⟩).sub (e a ⟨ha,hab.trans hb.le⟩)
    apply le_of_tendsto hlim
    filter_upwards with N
    rw [← sum_sub_distrib]
    have one (n : ℕ) : term n b - term n a ≤ (2*(k : ℝ)+2)*
        (length (inc n a) (inc n b)+length (dec n b) (dec n a)) := by
      obtain ⟨⟨hi₁,hi₂,hi₃⟩,⟨hd₁,hd₂,hd₃⟩⟩ := coordinates n ha hab hb
      have hi := weighted_diff k hi₁ hi₂ hi₃ (ih hi₁ hi₂ hi₃)
      have hd := weighted_diff k hd₁ hd₂ hd₃ (ih hd₁ hd₂ hd₃)
      change (density k (inc n b)*(inc n b)^2-density k (dec n b)*(dec n b)^2) -
          (density k (inc n a)*(inc n a)^2-density k (dec n a)*(dec n a)^2) ≤ _
      linarith only [hi,hd]
    apply (sum_le_sum (s := range N) (fun n _ => one n)).trans
    rw [← mul_sum]
    push_cast
    have h := mul_le_mul_of_nonneg_left (contraction N ha hab hb) (show 0 ≤ 2*(k : ℝ)+2 by positivity)
    linarith only [h]

theorem inner_lipschitz (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    density k b - density k a ≤ 3*(k : ℝ)*(b-a) := by
  have h := (increment k ha hab (by linarith : b < 1)).trans
    (mul_le_mul_of_nonneg_left (upper ha hab hb) (show 0 ≤ 2*(k : ℝ) by positivity))
  nlinarith only [h,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hab)]

#print axioms increment
#print axioms inner_lipschitz

end Arxiv.«2501.03234».ThetaPrefixWeightedRegularity
