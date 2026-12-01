import Green97PeriodGapEstimate
import Green97PrimeSlopeMultiplicity
import Green97ToroidalRootGrowth

/-! Along each fixed least-prime family, the periodic exceptions have an explicit relative asymptotic. -/

namespace Green97PeriodicMainTerm

open Filter Green97 Green97StabilizerInversion Green97DivisorPeriodCount Green97PeriodicQueensBound
open Green97DominantPeriod Green97PeriodGapEstimate Green97PrimeSlopeMultiplicity Green97ToroidalRootGrowth
open scoped Topology Asymptotics

/-- Extend the positive-degree periodic count to a function on natural numbers. -/
noncomputable def periodic (n : ℕ) : ℕ := if z : n = 0 then 0 else @periodicCount n ⟨z⟩

noncomputable def leastPrimeLayer (p : ℕ) : Filter ℕ :=
  toroidalDegrees ⊓ Filter.principal {d | (d*p).minFac = p}

def mainTerm (p d : ℕ) : ℕ := (p-3) * (numToroidalQueens d * p^d)

theorem main_term_error {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (bk : type_of% @Green97.green_97.variants.bowtell_keevash) :
    ∀ᶠ d in leastPrimeLayer p,
      0 < mainTerm p d ∧ mainTerm p d ≤ periodic (d*p) ∧
      2^d * (periodic (d*p) - mainTerm p d) ≤ mainTerm p d := by
  obtain ⟨c, hc, he⟩ := bowtell_keevash_lower bk
  have l : leastPrimeLayer p ≤ toroidalDegrees := inf_le_left
  have la : leastPrimeLayer p ≤ atTop := l.trans (show toroidalDegrees ≤ atTop from inf_le_left)
  have hLayer : ∀ᶠ d in leastPrimeLayer p, (d*p).minFac = p :=
    (show leastPrimeLayer p ≤ Filter.principal {d | (d*p).minFac = p} from inf_le_right)
      (by simp)
  filter_upwards [l he, hLayer, la (eventually_ge_atTop (4*(p+1))),
    la (eventually_ge_atTop ((2*c)^(2*(p+1))))] with d ht hfac hd hlarge
  have dp : 0 < d := by omega
  have : NeZero (d*p) := ⟨(Nat.mul_pos dp hp.pos).ne'⟩
  have hpos : 0 < numToroidalQueens d := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, dp.ne'] at ht
  have ps := prime_slopes hp h3
  have w : weight (d*p) d = mainTerm p d := by
    simp only [weight, Nat.mul_div_cancel_left _ dp, ps, mainTerm]
  have hbound := fixed_prime_gap (d*p) p c d (by nlinarith [dp, hp.pos]) hfac rfl hd hc
    (hlarge.trans (Nat.le_mul_of_pos_right d hp.pos)) ht (by rw [ps]; omega)
  rw [w] at hbound
  have hper : periodic (d*p) = periodicCount (d*p) := dif_neg (NeZero.ne _)
  rw [hper]
  exact ⟨Nat.mul_pos (by omega) (Nat.mul_pos hpos (pow_pos hp.pos _)), hbound⟩

theorem equivalent_of_error {L : Filter ℕ} (hL : L ≤ atTop) (u v : ℕ → ℕ)
    (hb : ∀ᶠ d in L, 0 < v d ∧ v d ≤ u d ∧ 2^d*(u d-v d) ≤ v d) :
    (fun d ↦ (u d : ℝ)) ~[L] (fun d ↦ (v d : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hz : Tendsto (fun d : ℕ ↦ (1/2 : ℝ)^d) L (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mono_left hL
  have hi : Tendsto (fun d : ℕ ↦ 1+(1/2 : ℝ)^d) L (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [hb] with d hd
    change 1 ≤ (u d : ℝ)/v d
    exact (one_le_div (by exact_mod_cast hd.1)).mpr (by exact_mod_cast hd.2.1)
  · filter_upwards [hb] with d hd
    change (u d : ℝ)/v d ≤ 1+(1/2 : ℝ)^d
    have h : (2:ℝ)^d*((u d:ℝ)-(v d:ℝ)) ≤ (v d:ℝ) := by
      rw [← Nat.cast_sub hd.2.1]
      exact_mod_cast hd.2.2
    rw [div_pow, one_pow]
    apply (div_le_iff₀ (by exact_mod_cast hd.1)).mpr
    field_simp
    nlinarith only [h]

theorem periodic_asymptotic {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (bk : type_of% @Green97.green_97.variants.bowtell_keevash) :
    (fun d ↦ (periodic (d*p) : ℝ)) ~[leastPrimeLayer p] (fun d ↦ (mainTerm p d : ℝ)) :=
  equivalent_of_error (show leastPrimeLayer p ≤ atTop from
    le_trans (show leastPrimeLayer p ≤ toroidalDegrees from inf_le_left) inf_le_left)
    _ _ (main_term_error hp h3 bk)

end Green97PeriodicMainTerm
