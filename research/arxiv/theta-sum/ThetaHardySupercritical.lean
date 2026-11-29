import ThetaHardyDegreeScale
import ThetaHardyCenterAsymptotic

/-! The exact error asymptotic when the number of moments grows faster than the modulus scale. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySupercritical
open ThetaHardyDegreeScale ThetaHardyCrossoverRows ThetaHardyCenterAsymptotic
open ThetaHardyBinomialResidual ThetaDiagonalConstant

variable {ι : Type*} {l : Filter ι} {k p : ι → ℕ} {d : ℝ}

lemma degree_grows (hd : 0<d) (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1)
    (h : Tendsto (fun i => ratio d (k i) (p i)) l atTop) : Tendsto k l atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  apply tendsto_atTop_mono' l _ h
  filter_upwards [hp] with i hi
  have pp : (1:ℝ)≤p i := by exact_mod_cast hi.1.pos
  exact div_le_self (Nat.cast_nonneg _) (one_le_rpow pp hd.le)

theorem asymptotic (hd : 0<d) (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1)
    (h : Tendsto (fun i => ratio d (k i) (p i)) l atTop) :
    Tendsto (fun i => discrepancy (k i) d (p i)-log (ratio d (k i) (p i))/(2*d)) l
      (𝓝 (shift d-diagonalConstant)) := by
  have K := degree_grows hd hp h
  have hK := K.eventually_gt_atTop 0
  have H := (ThetaHardyCenterAsymptotic.original hd).comp K
  have Z : Tendsto (fun i => missed (k i) d (p i)) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    have b : ∀ᶠ i in l,|missed (k i) d (p i)|≤powerCost d*(ratio d (k i) (p i))^(-(1/d)) := by
      filter_upwards [hp,hK] with i hi hk
      exact remainder hd hk hi.1.pos
    have zlim := ((tendsto_rpow_neg_atTop (one_div_pos.mpr hd)).comp h).const_mul (powerCost d)
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) b (by simpa only [mul_zero,Function.comp_apply] using zlim)
  have t := (H.sub_const diagonalConstant).add Z
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [hp,hK] with i hi hk
  let : Fact (p i).Prime := ⟨hi.1⟩
  have e := log_ratio hd hk hi.1.pos
  unfold mainTerm at e
  rw [identity hi.2]
  dsimp only [Function.comp_apply]
  linarith only [e]

theorem diverges (hd : 0<d) (hp : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1)
    (h : Tendsto (fun i => ratio d (k i) (p i)) l atTop) :
    Tendsto (fun i => discrepancy (k i) d (p i)) l atTop := by
  have L := ((tendsto_log_atTop.comp h).atTop_div_const (by positivity : 0<2*d)).atTop_add (asymptotic hd hp h)
  exact L.congr' (Eventually.of_forall (fun i => by simp only [Function.comp_apply];ring))

theorem fixed_prime (hd : 0<d) {p : ℕ} (hp : p.Prime) (ho : p%2=1) :
    Tendsto (fun k => discrepancy k d p) atTop atTop := by
  exact diverges hd (Eventually.of_forall (fun _ => ⟨hp,ho⟩))
    (tendsto_natCast_atTop_atTop.atTop_div_const (rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) d))

#print axioms asymptotic
#print axioms diverges
#print axioms fixed_prime
end Arxiv.«2501.03234».ThetaHardySupercritical
