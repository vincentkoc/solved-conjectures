import Green51MultiplicityCutoffs
import Green51MovingCountThresholds
import Green51SumsetMultiplicityBound

/-! # The Gaussian cutoff for the reference count from the actual omissions -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Filter Real Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51GaussianPlaneWindow Green51OmissionHyperplaneWindow Green51ConditionalPlaneRanks Green53BasisHoles
open scoped Classical Topology

noncomputable def tailRef (n r : ℕ) (p v : ℝ) := prob p (univ : Finset (Cube (n+2))) (fun A =>
  v< log (max 1 (graphMean (n+2-r) r (vacancies A))))

theorem reference_eq {n r : ℕ} (hr : 0< r) (p : ℝ) {v : ℝ} (vp : 0< v) :
    tailRef n r p v=tracking n p (fun D => D.card< cut r n v) := by
  apply expect_congr_on
  intro A _
  let D := (sites n)∩(A+A)ᶜ
  have hK : vacancies A=D.card := by
    unfold vacancies
    apply congrArg Finset.card
    ext x
    simp [D,sites]
  have h := reference_cut (n:=n) hr vp (vacancies A)
  by_cases hit : vacancies A<cut r n v
  · exact (if_pos (h.mpr hit)).trans (if_pos (hK ▸ hit : D.card<cut r n v)).symm
  · exact (if_neg (h.not.mpr hit)).trans (if_neg (hK ▸ hit : ¬D.card<cut r n v)).symm

theorem reference_limit {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x y : ℝ} (yp : 0< y)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (v : ℕ → ℝ) (scale : Tendsto (fun n => v n/sqrt (flatTarget r n)) atTop (𝓝 y)) :
    Tendsto (fun n => tailRef n r (p n) (v n)) atTop (𝓝 (normalCDF (-y/gain r-x))) := by
  have hc : 0≤2*slope r := mul_nonneg (by norm_num) (slope_pos hr).le
  obtain ⟨small,err,_,tiny⟩ := linear_mark_budget p hc (linear_cap hr center)
  have live := ((center_grows (target_pos hr) (target_grows hr) center).2).eventually_ge_atTop 1
  have vp := scale.eventually (lt_mem_nhds yp)
  have z := ceil_displacement (target_pos hr) (target_grows hr) (raw_displacement hr v scale)
  have lim := below_moving p (fun n => cut r n (v n)) (flatTarget r) (target_pos hr) (target_grows hr)
    center z small err
  have rate := (continuous_sqrt.continuousAt.tendsto.comp tiny).const_mul (32:ℝ)
  rw [sqrt_zero,mul_zero] at rate
  let B := fun n => below (vacancy n (p n)) n (cut r n (v n))
  have delta : Tendsto (fun n => tailRef n r (p n) (v n)-B n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ rate
    filter_upwards [vp,live,tiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024))] with n h m b
    have positive : 0< v n := (div_pos_iff_of_pos_right (sqrt_pos.mpr (target_pos hr n))).mp h
    rw [Real.norm_eq_abs,reference_eq hr (p n) positive]
    exact physical_discrepancy (p n).2.1 (p n).2.2 m b.le (fun D => D.card< cut r n (v n))
  simpa only [sub_add_cancel,zero_add,B] using delta.add lim

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.reference_eq
#print axioms Green51FlatMultiplicityLaw.reference_limit
