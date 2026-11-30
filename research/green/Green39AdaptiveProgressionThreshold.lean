import Green39AllDirectionsVacancy
import Green39AdaptiveSlopeWindow

/-! # Two-sided bounds for the adaptive arithmetic-progression covering window -/

open Finset Real Filter Topology Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39DirectionScale Green39ProgressionBudgetRegimes Green39PrimeDirectionTails
open Green39AdaptiveDirectionEvent Green39AdaptiveSlopeWindow Green39AllDirectionsVacancy
open Green39GapWindowScale Green39CouponWindowScale
open scoped Classical Pointwise

namespace Green39AdaptiveProgressionThreshold

theorem critical_upper {c : ℝ} (large : log 8<c) :
    Tendsto (probability 1 c) atTop (𝓝 1) ∧
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val (K p) (width 1 c p):ℝ)) atTop (𝓝 1) := by
  have bound := transfer 1 c (halfCentre 1 c) (fun p => div_pos (exp_pos (-r 1 c (-1) p)) (by norm_num : (0:ℝ)<2))
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (critical large) tendsto_const_nhds
      (fun p => (bound p).1) (fun p => (bound p).2.1.trans (bound p).2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (critical large) tendsto_const_nhds
      (fun p => (bound p).1.trans (bound p).2.1) (fun p => (bound p).2.2)

theorem union_decay {c : ℝ} (small : c< -log 2) :
    Tendsto (fun p : Prime => p.val*exp (-r 1 c 1 p)) atTop (𝓝 0) := by
  have slope : Tendsto (fun p : Prime => r 1 c 1 p/log (K p)) atTop (𝓝 (exp (-c))) := by
    simpa only [r,rpow_one] using intensity_ratio 1 c 1
  have beyond : 2<exp (-c) := by
    have h := exp_lt_exp.mpr (by linarith : log 2< -c)
    rwa [exp_log (by norm_num : (0:ℝ)<2)] at h
  obtain ⟨b,lb,bu⟩ := exists_between beyond
  have decay := (tendsto_rpow_neg_atTop (sub_pos.mpr lb)).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sample_top)
  have lim := modulus_ratio.mul decay
  simp only [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall (fun p => mul_nonneg (Nat.cast_nonneg p.val) (exp_pos _).le)) _ lim
  filter_upwards [slope.eventually_const_lt bu,sample_top.eventually (log_top.eventually_gt_atTop (0:ℝ)),
    sample_top.eventually_ge_atTop (1:ℕ)] with p large lg k1
  have kp : 0<(K p:ℝ) := by exact_mod_cast (show 0<K p by omega)
  have bound := (lt_div_iff₀ lg).mp large
  have upper := exp_le_exp.mpr (neg_le_neg bound.le)
  change (p.val:ℝ)*exp (-r 1 c 1 p)≤(p.val:ℝ)/(K p:ℝ)^2*(K p:ℝ)^(-(b-2))
  refine (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)).trans_eq ?_
  rw [show -(b-2)=2-b by ring,rpow_sub kp,Real.rpow_ofNat,rpow_def_of_pos kp]
  rw [mul_comm b (log (K p)),exp_neg];field_simp

theorem critical_lower {c : ℝ} (small : c< -log 2) :
    Tendsto (probability 1 c) atTop (𝓝 0) := by
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ))
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_top)
  have lim := (union_decay small).add ((inv.pow 6).const_mul 16)
  simp only [zero_pow (by decide : 6≠0),mul_zero,add_zero] at lim
  apply squeeze_zero' (Eventually.of_forall (fun p => by unfold probability Green39IndependentSliceProbability.chance;positivity)) _ lim
  filter_upwards [admissible (γ:=1) le_rfl c 1] with p ⟨two,_,room,_⟩
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨sp,tp,bound⟩ := Green39ExactDirectionTail.upper_sample (p:=p.val) rfl two
    (wins (width 1 c p)) (fun _ _ sub => increasing _ sub)
  have norm : density 1 (K p)+(1-density 1 (K p))=1 := by ring
  have union := all_directions norm sp tp room
  apply bound.trans
  apply (add_le_add union (le_refl _)).trans_eq
  change (p.val:ℝ)*exp (-r 1 c 1 p)+16/(J p:ℝ)^6=
    (p.val:ℝ)*exp (-r 1 c 1 p)+16*(1/(J p:ℝ))^6
  simp [div_eq_mul_inv]

/-- In particular, even after seeing the sample, one arithmetic progression of any
fixed multiple of the source sample size almost surely fails to cover the group. -/
theorem linear_budget_fails (C : ℕ) :
    Tendsto (fun p : Prime => (let _ : Fact p.val.Prime := ⟨p.property⟩
      Green39IndependentSliceProbability.chance (wins (p:=p.val) (C*K p)) (K p))) atTop (𝓝 0) := by
  let c : ℝ := -log 2-1
  have low := critical_lower (show c< -log 2 by dsimp [c];linarith)
  apply squeeze_zero' (Eventually.of_forall (fun p => by
    let _ : Fact p.val.Prime := ⟨p.property⟩
    unfold Green39IndependentSliceProbability.chance;positivity)) _ low
  filter_upwards [sample_top.eventually ((growing 1 c).eventually_ge_atTop (C:ℝ))] with p large
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have fit : C*K p≤width 1 c p := by
    apply Nat.le_floor
    push_cast
    simpa only [mul_comm (C:ℝ)] using mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (K p))
  unfold probability Green39IndependentSliceProbability.chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro A h
  obtain ⟨sz,d,nz,full⟩ := Green39SliceExtensions.mem_good.mp h
  have incl : Green39DirectedGapMarks.progression d (C*K p)⊆Green39DirectedGapMarks.progression d (width 1 c p) :=
    image_subset_image (range_mono fit)
  exact Green39SliceExtensions.mem_good.mpr ⟨sz,d,nz,eq_univ_of_forall (fun x =>
    (add_subset_add (Subset.rfl : A⊆A) incl) (full ▸ mem_univ x))⟩

#print axioms linear_budget_fails
#print axioms critical_upper
#print axioms critical_lower

end Green39AdaptiveProgressionThreshold
