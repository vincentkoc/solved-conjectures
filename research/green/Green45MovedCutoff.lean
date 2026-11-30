import Green45MovedWeightedCost
import Green45RoughSieveEnvelope

/-! # A necessary cutoff for a multiple cover with fixed exceptional prime factors -/

namespace Green45MovedCutoff

open Finset Real Filter Green45MovedResidueDebt Green45MovedWeightedCost
open Green45RoughSieveEnvelope Green45MovedTailCapacity
open scoped Topology

/-- For r+2 hits, the zero-class stage, apart from switched divisors of D,
must end by N exp(-c (log log N)^r). -/
theorem cutoff {D r : ℕ} (dp : 0 < D) (rp : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ → ℕ) (Y : ℕ),
      0 < Y → Y ≤ N → Covers (r+2) N a →
      (∀ p ∈ D.primeFactors, ¬ a p ≡ 0 [MOD p]) →
      (∀ p ∈ N.primesLE, p ≤ Y → ¬ p ∣ D → a p ≡ 0 [MOD p]) →
      b*log (log N)^r ≤ log ((N:ℝ)/Y) := by
  obtain ⟨c,cp,cost⟩ := weighted_cost dp r
  obtain ⟨U,up,term⟩ := uniform_tail
  let b := min (c/(2*U)) 1
  have bp : 0 < b := lt_min (by positivity) one_pos
  have lg := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pw := (tendsto_pow_atTop (α:=ℝ) rp.ne').comp (tendsto_log_atTop.comp lg)
  have little := lg.eventually ((isLittleO_pow_log_id_atTop (n:=r)).bound (by norm_num : (0:ℝ)<1/2))
  refine ⟨b,bp,?_⟩
  filter_upwards [cost,term,little,pw.eventually_ge_atTop (4*U/c),
    (tendsto_log_atTop.comp lg).eventually_ge_atTop 0,eventually_ge_atTop 2]
    with N paid envelope small many pos np a Y yp yn cover avoid zero
  change 4*U/c ≤ log (log N)^r at many
  change 0 ≤ log (log N) at pos
  have nr : (1:ℝ) < N := by exact_mod_cast np
  have yr : (0:ℝ) < Y := by exact_mod_cast yp
  have ln := log_pos nr
  have mass := pow_nonneg pos r
  by_cases square : N ≤ Y^2
  · have sub : moved N D a ⊆ tail Y N := by
      intro p hp
      obtain ⟨mem,nd,sw⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem,lt_of_not_ge fun h => sw (zero p mem h nd)⟩
    have widen : (∑ p ∈ moved N D a, ((((N/D)/p:ℕ):ℝ)+1)) ≤
        ∑ p ∈ tail Y N, (((N/p:ℕ):ℝ)+1) := by
      calc
        _ ≤ ∑ p ∈ moved N D a, (((N/p:ℕ):ℝ)+1) := by
          apply sum_le_sum
          intro p _
          exact add_le_add_left (by exact_mod_cast Nat.div_le_div_right (Nat.div_le_self N D) : (((N/D)/p:ℕ):ℝ) ≤ (N/p:ℕ)) 1
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    have total := (paid a cover avoid).trans ((mul_le_mul_of_nonneg_right widen ln.le).trans (envelope Y yn square))
    have cut : c*log (log N)^r ≤ U*(2+log ((N:ℝ)/Y)) := by
      apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ (by linarith)
      convert total using 1 <;> ring
    have large := (div_le_iff₀ cp).mp many
    have half : c/(2*U)*log (log N)^r ≤ log ((N:ℝ)/Y) := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<2*U)]
      nlinarith only [large,cut]
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) mass).trans half
  · have nwide : (Y:ℝ)^2 ≤ N := by exact_mod_cast (le_of_lt (lt_of_not_ge square))
    have l := log_le_log (pow_pos yr 2) nwide
    rw [log_pow] at l
    have half : log (log N)^r ≤ 1/2*log N := by
      simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg mass,abs_of_nonneg ln.le] using small
    rw [log_div (by linarith : (N:ℝ) ≠ 0) yr.ne']
    refine (mul_le_mul_of_nonneg_right (min_le_right ..) mass).trans ?_
    norm_num only [Nat.cast_ofNat] at l
    linarith

end Green45MovedCutoff

#print axioms Green45MovedCutoff.cutoff
