import Green51FibreIntervalCovers
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # The slope construction gives a dimension-zero set of limiting frequencies -/

open Filter Set Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal
namespace Green51FibreLaws

private theorem interval_diam (j d : ℕ) (word : Fin (j+d) → Bool) :
    ediam (interval j d word)=ENNReal.ofReal (lengthAt j d) := by
  unfold interval;rw [Real.ediam_Icc];congr 1;ring

private theorem length_root (j d : ℕ) (hd : 0 < d) :
    ENNReal.ofReal (lengthAt j d)^(1/(d:ℝ)) = ENNReal.ofReal ((1/4:ℝ)^j) := by
  have dn : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  rw [ENNReal.ofReal_rpow_of_nonneg (by unfold lengthAt;positivity) (by positivity)]
  congr 1
  rw [lengthAt,←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
  field_simp
  simp

private theorem interval_cost (j d : ℕ) (hd : 0 < d) :
    (∑ w : Fin (j+d) → Bool, ediam (interval j d w)^(1/(d:ℝ))) =
    ENNReal.ofReal ((2:ℝ)^d*(1/2)^j) := by
  have real : (2^(j+d):ℕ) • ((1/4:ℝ)^j)=(2:ℝ)^d*(1/2)^j := by
    simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,Nat.cast_mul]
    calc
      _ = 2^d*(2^j*(1/4:ℝ)^j) := by ring
      _ = _ := by rw [←mul_pow];norm_num
  calc
    _ = (2^(j+d):ℕ) • ENNReal.ofReal ((1/4:ℝ)^j) := by
      simp only [interval_diam,length_root j d hd,Finset.sum_const,Finset.card_univ,
        Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    _ = _ := by rw [←ENNReal.ofReal_nsmul,real]

theorem small_measure (d : ℕ) (hd : 0 < d) :
    μH[1/(d:ℝ)] (Set.range singletonLimit)=0 := by
  have geo : Tendsto (fun j:ℕ => (1/4:ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hn : d≠0 := hd.ne'
  have shrink : Tendsto (fun j => ENNReal.ofReal (lengthAt j d)) atTop (𝓝 0) := by
    simpa [lengthAt,hn] using ENNReal.tendsto_ofReal (geo.pow d)
  have h := hausdorffMeasure_le_liminf_sum (1/(d:ℝ)) (Set.range singletonLimit)
    (fun j => ENNReal.ofReal (lengthAt j d)) shrink (fun j => interval j d)
    (Eventually.of_forall fun j w => (interval_diam j d w).le)
    (Eventually.of_forall fun j => intervals_cover j d hd)
  have decay : Tendsto (fun j:ℕ => (1/2:ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have total : Tendsto (fun j => ENNReal.ofReal ((2:ℝ)^d*(1/2)^j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (decay.const_mul ((2:ℝ)^d))
  simpa only [interval_cost _ _ hd,total.liminf_eq,nonpos_iff_eq_zero] using h

theorem dimension_zero : dimH (Set.range singletonLimit)=0 := by
  by_contra ne
  obtain ⟨s,hs,between⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr ne)
  have spos : 0 < (s:ℝ) := by exact_mod_cast (show (0:ℝ≥0)<s from ENNReal.coe_pos.mp hs)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt spos
  let t : ℝ≥0 := 1/((n:ℝ≥0)+1)
  have val : (t:ℝ)=1/(n+1:ℕ) := by simp [t]
  have hzero : μH[(t:ℝ)] (Set.range singletonLimit)=0 := by rw [val];exact small_measure _ (by omega)
  have bound := dimH_le_of_hausdorffMeasure_ne_top (d:=t) (hzero ▸ ENNReal.zero_ne_top)
  have ts : t<s := by dsimp only [t];exact_mod_cast hn
  exact (lt_of_le_of_lt bound (ENNReal.coe_lt_coe.mpr ts)).not_ge between.le

end Green51FibreLaws
#print axioms Green51FibreLaws.dimension_zero
