import ShanksRecordEndpoints

/-! Interpolation across the actual record plateaus of the strict maximal gap. -/
namespace MaximalPrimeGap.RecordInterpolation
open Filter Asymptotics
open scoped Topology Asymptotics

theorem endpoints_global (h : InfiniteRecords) (hr : RecordLaw) (hl : LeftLaw) : GlobalLaw := by
  let L (x : ℝ) := below (cut x)
  let U (x : ℝ) := above h (cut x)
  have hL : Tendsto L atTop atTop := below_tendsto.comp cut_tendsto
  have hU : Tendsto U atTop atTop := (above_tendsto h).comp cut_tendsto
  have hg : ∀ᶠ x : ℝ in atTop, 0 < cut x := cut_tendsto.eventually (eventually_gt_atTop 0)
  have sides (x : ℝ) (hx : 0 < cut x) :
      start (L x) < x ∧ x ≤ start (U x) ∧ (sup_primeGap x : ℝ) = gap (L x) ∧
        previous (U x) = (sup_primeGap x : ℝ) := by
    obtain ⟨lo,hi⟩ := bracket h hx
    refine ⟨prime_lt_iff.mpr (below_lt hx), le_of_not_gt (fun e =>
      (le_above h (cut x)).not_gt (prime_lt_iff.mp e)), ?_, ?_⟩
    · exact_mod_cast lo
    · exact_mod_cast hi.trans lo.symm
  apply global_iff_ratio.mpr
  apply (hl.comp hU).squeeze' (hr.comp hL)
  · filter_upwards [hg,eventually_gt_atTop (1:ℝ)] with x hx hx'
    obtain ⟨_,hu,_,ht⟩ := sides x hx
    change previous (U x) / _ ≤ _
    rw [ht]
    apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (Real.log_pos hx'))
    exact pow_le_pow_left₀ (Real.log_pos hx').le (Real.log_le_log (by linarith) hu) 2
  · filter_upwards [hg] with x hx
    obtain ⟨ht,_,he,_⟩ := sides x hx
    change (sup_primeGap x : ℝ) / _ ≤ gap (L x) / _
    rw [he]
    have hp := start_gt_one (L x)
    apply div_le_div_of_nonneg_left (gap_pos _).le (sq_pos_of_pos (Real.log_pos hp))
    exact pow_le_pow_left₀ (Real.log_pos hp).le (Real.log_le_log (by linarith) ht.le) 2

/-- The two pinned limits differ exactly by relative jumps of the records. -/
theorem global_iff_records_and_jumps (h : InfiniteRecords) :
    GlobalLaw ↔ RecordLaw ∧ JumpLaw := by
  constructor
  · intro hg
    obtain ⟨hr,hl⟩ := global_endpoints h hg
    exact ⟨hr,(endpoints_iff_jump hr).mp hl⟩
  · rintro ⟨hr,hj⟩
    exact endpoints_global h hr ((endpoints_iff_jump hr).mpr hj)

#print axioms MaximalPrimeGap.RecordInterpolation.endpoints_global
#print axioms MaximalPrimeGap.RecordInterpolation.global_iff_records_and_jumps
end MaximalPrimeGap.RecordInterpolation
