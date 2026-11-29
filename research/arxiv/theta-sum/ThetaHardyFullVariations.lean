import ThetaHardySquareRootCutoff

/-! Uniform lower bounds for the positive and negative variations of the full canonical theta sum. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyFullVariations
open ThetaHardySquareRootCutoff ThetaHardyTotalLabelWeight ThetaHardySignedTailMass
open ThetaHardySignedTailCounts ThetaHardyThresholdSandwich ThetaHardyLargeRowMass
open ThetaSignedRowRemainder

def variation (p : ℕ) (neg : Bool) : ℝ := ∑ h∈aboveSign p 0 neg, |(S' h p:ℝ)|
def absolute (p : ℕ) : ℝ := ∑ h∈evenRows p, |(S' h p:ℝ)|

variable {ι : Type*} {l : Filter ι} {p : ι → ℕ}

theorem threshold (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) :
    Tendsto (fun i => subtotal (p i) ((p i:ℝ)/cutoff (p i))/(log (p i:ℝ))^2) l (𝓝 (1/(4*π^2))) := by
  obtain ⟨ct,sm,lg⟩ := scales
  have x := (ThetaHardyAbsoluteTailMass.original pr (ct.comp P) (sm.comp P)).mul ((lg.comp P).pow 2)
  have v : (1/π^2)*(1/2:ℝ)^2=1/(4*π^2) := by ring
  rw [v] at x
  apply x.congr'
  filter_upwards [(ct.comp P).eventually_gt_atTop 0] with i hi
  change 0<cutoff (p i) at hi
  change _/logScale (cutoff (p i))^2*(logScale (cutoff (p i))/log (p i:ℝ))^2=_
  simp only [Function.comp_apply,div_pow]
  rw [←mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 (ThetaHardyTotalLabelWeight.log_pos hi).ne')]

theorem absolute_lower (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop)
    {a : ℝ} (ha : a<1/(4*π^2)) :
    ∀ᶠ i in l,a*(p i)*(log (p i:ℝ))^2 < absolute (p i) := by
  filter_upwards [(threshold pr P).eventually (lt_mem_nhds ha),P.eventually_gt_atTop 1] with i hi pi
  have pp : 0<(p i:ℝ) := by exact_mod_cast (show 0<p i by omega)
  have lg : 0<log (p i:ℝ) := Real.log_pos (by exact_mod_cast pi)
  have u := sum_le_sum_of_subset_of_nonneg (filter_subset .. :
      above (p i) ((p i:ℝ)/cutoff (p i))⊆evenRows (p i))
      (fun h _ _ => show 0≤|(S' h (p i):ℝ)| from abs_nonneg _)
  change a< subtotal (p i) _/(log (p i:ℝ))^2 at hi
  rw [lt_div_iff₀ (sq_pos_of_pos lg)] at hi
  simp only [subtotal,magnitude,←sum_div] at hi
  rw [lt_div_iff₀ pp] at hi
  unfold absolute
  rw [mul_right_comm] at hi
  exact hi.trans_le u

theorem signed_threshold (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop)
    {c : ℝ} (hc : c<1/(16*π^2)) :
    ∀ᶠ i in l,∀ neg : Bool,c*(log (p i:ℝ))^2 < part (p i) ((p i:ℝ)/cutoff (p i)) neg := by
  let A : ℝ := 1/(4*π^2)
  have a : 0<A := by dsimp [A];positivity
  have b : c<A/4 := by convert hc using 1;dsimp [A];ring
  let δ := (A/4-c)/(2*A)
  have d : 0<δ := div_pos (sub_pos.mpr b) (by positivity)
  have v : c<(1/4-δ)*A := by dsimp [δ];field_simp [a.ne'];nlinarith only [b,a]
  have T := threshold pr P
  have low := (T.const_mul (1/4-δ)).eventually (lt_mem_nhds v)
  have nz := T.eventually (lt_mem_nhds a)
  obtain ⟨ct,sm,_⟩ := scales
  filter_upwards [ThetaHardyWeightedQuarterTails.original pr (ct.comp P) (sm.comp P) d,
    low,nz,P.eventually_gt_atTop 1] with i q lo ne pi neg
  let y : ℝ := (p i:ℝ)/cutoff (p i)
  have L : 0<(log (p i:ℝ))^2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast pi))
  change 0< subtotal (p i) y/(log (p i:ℝ))^2 at ne
  have nz' := (div_pos_iff_of_pos_right L).mp ne
  have shareB := (q neg).1
  change 1/4-δ < part (p i) y neg/subtotal (p i) y at shareB
  rw [lt_div_iff₀ nz'] at shareB
  change c<(1/4-δ)*(subtotal (p i) y/(log (p i:ℝ))^2) at lo
  rw [←mul_div_assoc,lt_div_iff₀ L] at lo
  exact lo.trans shareB

theorem signed_lower (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop)
    {c : ℝ} (hc : c<1/(16*π^2)) :
    ∀ᶠ i in l,∀ neg : Bool,c*(p i)*(log (p i:ℝ))^2 < variation (p i) neg := by
  filter_upwards [signed_threshold pr P hc, P.eventually_gt_atTop 0] with i ht pi neg
  let y : ℝ := (p i:ℝ)/cutoff (p i)
  have y0 : 0≤y := by dsimp [y];positivity
  have pp : 0<(p i:ℝ) := Nat.cast_pos.mpr pi
  have k := ht neg
  change c*(log (p i:ℝ))^2 < part (p i) y neg at k
  have sub : aboveSign (p i) y neg ⊆ aboveSign (p i) 0 neg := by
    intro h hh
    exact mem_filter.mpr ⟨(mem_filter.mp hh).1,y0.trans_lt (mem_filter.mp hh).2⟩
  have u := sum_le_sum_of_subset_of_nonneg sub (fun h _ _ => show 0≤|(S' h (p i):ℝ)| from abs_nonneg _)
  simp only [part,magnitude,←sum_div] at k
  rw [lt_div_iff₀ pp] at k
  unfold variation
  exact lt_of_lt_of_le (by linarith only [k]) u

#print axioms threshold
#print axioms absolute_lower
#print axioms signed_threshold
#print axioms signed_lower
end Arxiv.«2501.03234».ThetaHardyFullVariations
