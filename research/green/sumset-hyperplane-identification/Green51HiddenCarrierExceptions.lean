import Green51HiddenQuotientExperiments
import Green51HiddenFlatSampling

/-! # Vanishing mass of full sumsets and bounded surviving families -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Filter Real Finset Green53BasisHoles Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow Green51GrowingOmissionLaw Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51ConditionalPlaneRanks
open scoped Classical Topology Pointwise

theorem empty_mark_bound {X : Type*} [DecidableEq X] (T : Finset X) {q : ℝ} (hi : q≤1) :
    prob q T (fun D => D=∅)≤ exp (-(T.card:ℝ)*q) := by
  have eq : prob q T (fun D => D=∅)=(1-q)^T.card := by
    calc
      _ = expect q T (fun D => ∏ _i∈D,(0:ℝ)) := by
        apply expect_congr_on
        intro D _
        by_cases h : D=∅
        · simp [h]
        · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
          rw [if_neg h,prod_eq_zero hi (by rfl)]
      _ = _ := by rw [Green51OmissionHyperplaneWindow.expect_product];simp
  rw [eq]
  calc
    _ ≤ (exp (-q))^T.card := pow_le_pow_left₀ (sub_nonneg.mpr hi) (by linarith [add_one_le_exp (-q)]) _
    _ = _ := by rw [←exp_nat_mul];congr 1;ring

theorem full_sumset_rare (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x)) :
    Tendsto (fun n => prob (p n) (univ : Finset (Cube (n+2))) (fun A => A+A=univ)) atTop (𝓝 0) := by
  have hr : 0<1 := by decide
  have grows := (center_grows (target_pos (r:=1) hr) (target_grows hr) center).2
  have cap := linear_cap hr center
  obtain ⟨_,_,_,budget0⟩ := linear_mark_budget p (mul_nonneg (by norm_num : (0:ℝ)≤2) (slope_pos hr).le) cap
  have tiny := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grows)
  have err := (continuous_sqrt.tendsto 0).comp budget0
  have upper : Tendsto (fun n => exp (-hole_mean n (p n))+32*sqrt (budget n (p n))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Pi.neg_apply,sqrt_zero,mul_zero,zero_add] using tiny.add (err.const_mul 32)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun n => (prob_unit (p n).2.1 (p n).2.2 _ _).1) ?_
  filter_upwards [grows.eventually_ge_atTop 1,budget0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024))] with n live small
  have e := (abs_le.mp (physical_discrepancy (p n).2.1 (p n).2.2 live small.le (fun D => D=∅))).2
  have ref := empty_mark_bound (sites n) (q:=vacancy n (p n)) (mark n (p n)).2.2
  have dom : prob (p n) (univ : Finset (Cube (n+2))) (fun A => A+A=univ)≤ tracking n (p n) (fun D => D=∅) := by
    apply prob_mono (p n).2.1 (p n).2.2
    intro A _ h
    simp [h]
  rw [show -(↑(sites n).card:ℝ)*vacancy n (p n) = -hole_mean n (p n) by simp [hole_mean]] at ref
  linarith

theorem bounded_family_rare (k : ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x)) :
    Tendsto (fun n => prob (p n) (univ : Finset (Cube (n+2))) (fun A => 0< contained 1 A ∧ contained 1 A≤2^k)/
      present n 1 (p n)) atTop (𝓝 0) := by
  have scale : Tendsto (fun n : ℕ => ((k+2:ℕ):ℝ)/sqrt (flatTarget 1 n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (target_grows (by decide : 0<1)))
  have lim := Green51HiddenQuotientExperiments.subcritical (r:=1) (by decide) (fun n => (p n:ℝ)) (Eventually.of_forall fun n => (p n).2)
    (fun _ => k+2) (δ:=1/2) (by norm_num) (by norm_num) center scale
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun n => div_nonneg ((prob_unit (p n).2.1 (p n).2.2 _ _).1) ((prob_unit (p n).2.1 (p n).2.2 _ _).1)
  · apply Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (prob_unit (p n).2.1 (p n).2.2 _ _).1
    apply prob_mono (p n).2.1 (p n).2.2
    intro A _ hA
    obtain ⟨pos,bnd⟩ := hA
    refine ⟨pos,?_⟩
    let D := (sites n)∩(A+A)ᶜ
    have c : contained 1 A=tally 1 D := contained_eq (by omega) A
    have bound := Green51HiddenQuotientExperiments.support_bound (n:=n+1) (r:=1) (k+2) D (c ▸ pos)
    have coeff : Green51HiddenQuotientExperiments.inside 1=(1/2:ℝ) := by norm_num [Green51HiddenQuotientExperiments.inside]
    rw [←c,coeff,one_div_pow,pow_add] at bound
    change 1/2< Green51HiddenQuotientExperiments.distance 1 (k+2) A
    unfold Green51HiddenQuotientExperiments.distance
    rw [Green51HiddenQuotientExperiments.physical_carriers (by omega : 1< n+2) A]
    have b : (contained 1 A:ℝ)≤(2:ℝ)^k := by exact_mod_cast bnd
    have prod : (contained 1 A:ℝ)*(1/((2:ℝ)^k*2^2))≤1/4 := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    change 1/2< Green51HiddenQuotientExperiments.tv 1 (k+2) D
    linarith

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.empty_mark_bound
#print axioms Green51AdaptiveFlatIdentification.full_sumset_rare
#print axioms Green51AdaptiveFlatIdentification.bounded_family_rare
