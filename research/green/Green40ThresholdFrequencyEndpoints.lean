import Green40OrdinaryFrequencyCriteria

/-! # Natural density exists exactly outside the open Green 40 cluster interval -/

open Finset Filter Topology Green40 Green40LogarithmicScale Green40SupportingClassDensities
  Green40ResidueDensityEndpoints Green40LogarithmicCutLaw Green40DensityBandFrequency
  Green40NaturalPeriodCounts Green40OrdinaryDensityDichotomy Green40OrdinaryFrequencyCriteria
open scoped Classical ENNReal

namespace Green40ThresholdFrequencyEndpoints

theorem zero_endpoint {R : ℕ} (hr : 0 < R) (x : ℝ) :
    distribution R x=0 ↔ ENNReal.ofReal x ≤ f R := by
  rw [lower_endpoint hr,le_iInf_iff]
  have cp (j : Fin R) : 0 < classDensity R j.val := zero_lt_one.trans_le (one_le_classDensity hr j.val)
  simp only [ENNReal.ofReal_le_ofReal_iff (cp _).le]
  by_cases hx : 0 < x
  · let t := fun j : Fin R => max 0 (min (Real.log 2) (Real.log (x/classDensity R j.val)))
    rw [distribution_formula hr hx]
    change (∑ j, t j)/(R*Real.log 2) = 0 ↔ _
    have rp : 0 < (R:ℝ) := by exact_mod_cast hr
    have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
    constructor
    · intro h j
      have sum := (div_eq_zero_iff.mp h).resolve_right (mul_pos rp lp).ne'
      by_contra! gt
      have logpos := Real.log_pos ((one_lt_div (cp j)).mpr gt)
      have b : t j ≤ ∑ i, t i := Finset.single_le_sum (f:=t) (fun i _ => show 0 ≤ t i from le_max_left ..) (Finset.mem_univ j)
      have tiny : 0 < t j := (lt_min lp logpos).trans_le (le_max_right ..)
      linarith
    · intro h
      have z (j : Fin R) : t j=0 := by
        have neg := Real.log_nonpos (div_nonneg hx.le (cp j).le) ((div_le_one (cp j)).mpr (h j))
        exact max_eq_left ((min_le_right ..).trans neg)
      simp [z]
  · simp only [distribution,if_neg hx,true_iff]
    exact fun j => (le_of_not_gt hx).trans (cp j).le

theorem one_endpoint {R : ℕ} (hr : 0 < R) (x : ℝ) :
    distribution R x=1 ↔ f_all R ≤ ENNReal.ofReal x := by
  rw [upper_endpoint hr,iSup_le_iff]
  have cp (j : Fin R) : 0 < classDensity R j.val := zero_lt_one.trans_le (one_le_classDensity hr j.val)
  by_cases hx : 0 < x
  · simp only [ENNReal.ofReal_le_ofReal_iff hx.le]
    let T := Real.log 2
    let t := fun j : Fin R => max 0 (min T (Real.log (x/classDensity R j.val)))
    have lp : 0 < T := Real.log_pos (by norm_num)
    have rp : 0 < (R:ℝ) := by exact_mod_cast hr
    have ub (j : Fin R) : t j ≤ T := max_le lp.le (min_le_left ..)
    have allT : (∑ _ : Fin R, T) = R*T := by simp
    rw [distribution_formula hr hx]
    change (∑ j, t j)/(R*T)=1 ↔ _
    constructor
    · intro h j
      have sum := (div_eq_iff (mul_pos rp lp).ne').mp h
      by_contra! bad
      have rel := Real.log_lt_log (div_pos hx (cp j)) ((div_lt_iff₀ (cp j)).mpr bad)
      have strict : t j < T := max_lt lp ((min_le_right ..).trans_lt rel)
      have ls := Finset.sum_lt_sum (s:=(univ:Finset (Fin R))) (fun i _ => ub i) ⟨j,mem_univ j,strict⟩
      rw [allT] at ls
      linarith
    · intro h
      have hit (j : Fin R) : t j = T := by
        have b := Real.log_le_log (by norm_num : (0:ℝ)<2) ((le_div_iff₀ (cp j)).mpr (h j))
        exact (show max 0 (min T (Real.log (x/classDensity R j.val)))=T by rw [min_eq_left b,max_eq_right lp.le])
      simp only [hit,allT,div_self (mul_pos rp lp).ne']
  · simp only [distribution,if_neg hx,zero_ne_one,false_iff,not_forall]
    let j : Fin R := ⟨0,hr⟩
    refine ⟨j,?_⟩
    rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hx),not_le]
    exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (cp j))

/-- An interior threshold has no natural density. Each endpoint belongs to
the side with ordinary frequency zero or one, respectively. -/
theorem natural_frequency_iff {R : ℕ} (hr : 0 < R) (x p : ℝ) :
    Tendsto (fun N : ℕ => ((((range N).filter (fun n => (minDensity n R).toReal ≤ x)).card : ℕ) : ℝ)/N)
      atTop (𝓝 p) ↔ (p=0 ∧ ENNReal.ofReal x ≤ f R) ∨ (p=1 ∧ f_all R ≤ ENNReal.ofReal x) := by
  change Tendsto (fun N : ℕ => ((((range N).filter (below R x)).card : ℕ) : ℝ)/N) atTop (𝓝 p) ↔ _
  simpa only [count_as_card,zero_endpoint hr,one_endpoint hr] using converges_iff hr x p

theorem density_exists_iff {R : ℕ} (hr : 0 < R) (x : ℝ) :
    (∃ p : ℝ, Tendsto (fun N : ℕ => count (below R x) N/N) atTop (𝓝 p)) ↔
      ENNReal.ofReal x ≤ f R ∨ f_all R ≤ ENNReal.ofReal x := by
  simp_rw [converges_iff hr,zero_endpoint hr,one_endpoint hr]
  constructor
  · rintro ⟨_,⟨_,lo⟩|⟨_,hi⟩⟩
    · exact Or.inl lo
    · exact Or.inr hi
  · rintro (lo|hi)
    · exact ⟨0,Or.inl ⟨rfl,lo⟩⟩
    · exact ⟨1,Or.inr ⟨rfl,hi⟩⟩

#print axioms zero_endpoint
#print axioms one_endpoint
#print axioms natural_frequency_iff
#print axioms density_exists_iff
end Green40ThresholdFrequencyEndpoints
