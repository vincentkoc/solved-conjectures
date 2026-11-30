import ShanksRecordBrackets

/-! Right and left limits of the running maximum at record-start primes. -/
namespace MaximalPrimeGap.RecordInterpolation
open Filter Asymptotics
open scoped Topology Asymptotics

noncomputable abbrev start (r : Record) : ℝ := p r.val
noncomputable abbrev gap (r : Record) : ℝ := primeGap r.val
noncomputable abbrev previous (r : Record) : ℝ := runningMax r.val
abbrev GlobalLaw : Prop := (fun x : ℝ => (sup_primeGap x : ℝ)) ~[atTop] (fun x => (Real.log x)^2)
abbrev RecordLaw : Prop := Tendsto (fun r : Record => gap r/(Real.log (start r))^2) atTop (𝓝 1)
abbrev LeftLaw : Prop := Tendsto (fun r : Record => previous r/(Real.log (start r))^2) atTop (𝓝 1)
abbrev JumpLaw : Prop := Tendsto (fun r : Record => previous r/gap r) atTop (𝓝 1)

theorem start_gt_one (r : Record) : 1 < start r := by
  have h := Nat.add_two_le_nth_prime r.val
  exact_mod_cast (show 1 < p r.val by dsimp [p]; omega)

theorem gap_pos (r : Record) : 0 < gap r := by
  apply Nat.cast_pos.mpr
  exact Nat.sub_pos_of_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _))

theorem start_tendsto (h : InfiniteRecords) : Tendsto start atTop atTop := by
  let _ : Nonempty Record := ⟨⟨0,isMaximalPrimeGapIndex_zero⟩⟩
  have hrec : Tendsto (fun r : Record => r.val) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro n
    obtain ⟨k,hk,hkn⟩ := h.exists_gt n
    exact ⟨⟨k,hk⟩,fun _ hu => hkn.le.trans hu⟩
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono (fun n =>
    (show n ≤ n+2 by omega).trans (Nat.add_two_le_nth_prime n)) tendsto_id
  exact tendsto_natCast_atTop_atTop.comp (hp.comp hrec)

theorem global_iff_ratio : GlobalLaw ↔
    Tendsto (fun x : ℝ => (sup_primeGap x:ℝ)/(Real.log x)^2) atTop (𝓝 1) :=
  isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1:ℝ)).mono fun _ hx =>
    pow_ne_zero 2 (Real.log_pos hx).ne')

theorem shifted_log_factor (h : InfiniteRecords) :
    Tendsto (fun r : Record => (Real.log (start r+1)/Real.log (start r))^2) atTop (𝓝 1) := by
  have ht := start_tendsto h
  have hd := ((Real.tendsto_log_comp_add_sub_log 1).comp ht).div_atTop (Real.tendsto_log_atTop.comp ht)
  have h₁ : Tendsto (fun r : Record => (1:ℝ)+(Real.log (start r+1)-Real.log (start r))/Real.log (start r))
      atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hd
  have h₂ : Tendsto (fun r : Record => Real.log (start r+1)/Real.log (start r)) atTop (𝓝 1) :=
    h₁.congr (fun r => by field_simp [(Real.log_pos (start_gt_one r)).ne']; ring)
  simpa using h₂.pow 2

theorem global_endpoints (h : InfiniteRecords) (hg : GlobalLaw) : RecordLaw ∧ LeftLaw := by
  have hs := start_tendsto h
  have hr := global_iff_ratio.mp hg
  constructor
  · have hs' : Tendsto (fun r : Record => start r + 1) atTop atTop :=
      tendsto_atTop_mono (fun (r : Record) => (show start r ≤ start r+1 by linarith)) hs
    have e := (hr.comp hs').mul (shifted_log_factor h)
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa only [one_mul] using e).congr
    intro r
    change (sup_primeGap (start r+1):ℝ)/(Real.log (start r+1))^2 * _ = _
    rw [right_value r.property,div_pow]
    have hz := (Real.log_pos (show 1 < start r+1 by linarith [start_gt_one r])).ne'
    field_simp [hz,(Real.log_pos (start_gt_one r)).ne']
  · apply (hr.comp hs).congr
    intro r
    change (sup_primeGap (start r):ℝ)/_ = _
    rw [left_value]

theorem endpoints_iff_jump (hr : RecordLaw) : LeftLaw ↔ JumpLaw := by
  constructor
  · intro hl
    have lim := hl.div hr one_ne_zero
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa only [div_one] using lim).congr
    intro r
    change (previous r / (Real.log (start r))^2) / (gap r / (Real.log (start r))^2) = previous r / gap r
    field_simp [(Real.log_pos (start_gt_one r)).ne',(gap_pos r).ne']
  · intro hj
    have lim := hj.mul hr
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa only [one_mul] using lim).congr
    intro r
    field_simp [(Real.log_pos (start_gt_one r)).ne',(gap_pos r).ne']

#print axioms MaximalPrimeGap.RecordInterpolation.shifted_log_factor
#print axioms MaximalPrimeGap.RecordInterpolation.global_endpoints
#print axioms MaximalPrimeGap.RecordInterpolation.endpoints_iff_jump
end MaximalPrimeGap.RecordInterpolation
