import DiophantineGapTwoBranches

/-! # The fixed-pair counting limit in the original finite-set predicate -/

open Filter
open scoped Topology
namespace DiophantineTuple.RegularDescent

theorem larger_thirds_limit {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hr : IsSquare (a*b+1)) :
    Tendsto (fun N : ℕ => ((largerThirds a b N).card:ℝ)/Real.log N) atTop
      (𝓝 (((seeds a b).card:ℝ)/Real.log (multiplier a b))) := by
  obtain ⟨C,hC⟩ := larger_thirds_logarithmic ha hab hr
  let k := ((seeds a b).card:ℝ)/Real.log (multiplier a b)
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => C/Real.log (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hz : Tendsto (fun N : ℕ => |((largerThirds a b N).card:ℝ)/Real.log N-k|)
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ hzero
    filter_upwards [eventually_gt_atTop b,eventually_gt_atTop 1] with N hN hn
    have hl : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hn)
    have h := div_le_div_of_nonneg_right (hC N hN) hl.le
    have he : ((largerThirds a b N).card:ℝ)/Real.log N-k =
        (((largerThirds a b N).card:ℝ)-k*Real.log N)/Real.log N := by
      field_simp
    rw [he,abs_div,abs_of_pos hl]
    exact h
  exact (tendsto_iff_dist_tendsto_zero).mpr (by simpa [Real.dist_eq] using hz)

theorem gap_two_limit {a : ℕ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ((largerThirds a (a+2) N).card:ℝ)/Real.log N) atTop
      (𝓝 (1/Real.log (multiplier a (a+2)))) := by
  have hr : IsSquare (a*(a+2)+1) := ⟨a+1,by ring⟩
  simpa only [gap_two_seeds,Finset.card_singleton,Nat.cast_one] using
    larger_thirds_limit ha (by omega : a<a+2) hr

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.larger_thirds_limit
#print axioms DiophantineTuple.RegularDescent.gap_two_limit
