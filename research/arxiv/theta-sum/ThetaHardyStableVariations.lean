import ThetaHardyFullVariations

/-! The two lower bounds persist after arbitrary rowwise perturbations of square-root size. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyStableVariations
open ThetaHardySquareRootCutoff ThetaHardySignedTailMass ThetaHardySignedTailCounts
open ThetaHardyLargeRowMass ThetaHardyQuarterLabels ThetaSignedRowRemainder

lemma finite {p : ℕ} (hp : 0<p) (neg : Bool) (F : ℕ → ℝ) {y δ : ℝ} (hy : 0≤y) (hd : 0≤δ)
    (hf : ∀ h∈evenRows p, |F h|≤δ*y) :
    (1-δ)*(p:ℝ)*part p y neg ≤ variation p (if neg then 1 else 0) F := by
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have j : (1-δ)*(p:ℝ)*part p y neg=(1-δ)*∑ h∈aboveSign p y neg, |(S' h p:ℝ)| := by
    simp only [part,magnitude,←sum_div]
    field_simp
  rw [j,mul_sum]
  apply (sum_le_sum (g:=excess p (if neg then 1 else 0) F) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun h _ _ => le_max_right _ _))
  intro h hh
  obtain ⟨hh,hs⟩ := mem_filter.mp hh
  have b := abs_le.mp (hf h hh)
  cases neg
  · simp only [signValue,Bool.false_eq_true,if_false,one_mul] at hs
    have pos := hy.trans hs.le
    simp only [abs_of_nonneg pos,Bool.false_eq_true,if_false,excess,zero_ne_one]
    exact (by nlinarith only [b.2,mul_le_mul_of_nonneg_left hs.le hd] : _≤(S' h p:ℝ)-F h).trans (le_max_left ..)
  · simp only [signValue,if_true,neg_one_mul] at hs
    have non : (S' h p:ℝ)≤0 := by linarith
    simp only [abs_of_nonpos non,if_true,excess]
    exact (by nlinarith only [b.1,mul_le_mul_of_nonneg_left hs.le hd] : _≤F h-(S' h p:ℝ)).trans (le_max_left ..)

theorem original {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop)
    {c : ℝ} (hc : c<1/(16*π^2)) :
    ∀ᶠ i in l,∀ neg : Bool,∀ F : ℕ → ℝ, (∀ h∈evenRows (p i), |F h|≤√(p i:ℝ)) →
      c*(p i)*(log (p i:ℝ))^2 < variation (p i) (if neg then 1 else 0) F := by
  obtain ⟨g,cg,hg⟩ := exists_between (max_lt hc (by positivity : 0<1/(16*π^2)))
  have gp := (le_max_right c (0:ℝ)).trans_lt cg
  let δ := (g-max c 0)/(2*g)
  have d : 0<δ := div_pos (sub_pos.mpr cg) (by positivity)
  have eq : δ*g=(g-max c 0)/2 := by dsimp [δ];field_simp
  have d1 : 0<1-δ := by apply pos_of_mul_pos_left (b:=g) _ gp.le;nlinarith only [eq,cg,gp,le_max_right c 0]
  have vc : c<(1-δ)*g := by linarith only [eq,cg,le_max_left c 0]
  have Z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_log_atTop.comp
    (tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)))
  filter_upwards [ThetaHardyFullVariations.signed_threshold pr P hg,
    Z.eventually (gt_mem_nhds d),(scales.1.comp P).eventually_gt_atTop 0,P.eventually_gt_atTop 1] with i huge sm ci pi neg F hf
  have pp : 0<(p i:ℝ) := Nat.cast_pos.mpr (by omega)
  have p1 : (1:ℝ)<p i := by exact_mod_cast pi
  have r : 1<root (p i) := by simpa only [root,Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) p1
  have ln := Real.log_pos r
  have rt : (root (p i))^2=(p i:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  change 1/log (root (p i))<δ at sm
  have ct : (cutoff (p i):ℝ)≤root (p i)/log (root (p i)) := Nat.floor_le (by dsimp [window];positivity)
  have cu : (0:ℝ)<cutoff (p i) := Nat.cast_pos.mpr ci
  have cut : root (p i)≤δ*((p i:ℝ)/cutoff (p i)) := by
    rw [←mul_div_assoc,le_div_iff₀ cu]
    have a := mul_le_mul_of_nonneg_left ct (by linarith : 0≤root (p i))
    have b := mul_le_mul_of_nonneg_right sm.le pp.le
    rw [←mul_div_assoc,←sq,rt] at a
    rw [one_div,inv_mul_eq_div] at b
    exact a.trans b
  have f := finite (Nat.cast_pos.mp pp) neg F (by positivity : 0≤(p i:ℝ)/cutoff (p i)) d.le
    (fun h hh => (hf h hh).trans cut)
  have t := mul_lt_mul_of_pos_left (huge neg) (mul_pos d1 pp)
  have z := mul_lt_mul_of_pos_right vc (mul_pos pp (sq_pos_of_pos (Real.log_pos p1)))
  linarith only [f,t,z]

#print axioms finite
#print axioms original
end Arxiv.«2501.03234».ThetaHardyStableVariations
