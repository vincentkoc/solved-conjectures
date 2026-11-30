import Green43AlgebraicWindowWeight
import Green43AlgebraicMatchedWeight

/-! # Positive density for fitted residue assignments in a power window -/

namespace Green43AlgebraicPowerSieve

open Filter Finset Real Polynomial Green43 Green43AlgebraicPrimeBands Green43AlgebraicWindowWeight
  Green43AlgebraicMatchedWeight
open scoped Classical Topology

/-- Both the polynomial and the residue function are chosen after the interval.
Only primes in the interior half of the logarithmic window need to fit. -/
theorem power_windows {α β D : ℝ} (ha : 0 < α) (hab : α < β) (hb : β < 1) (hD : 0 < D)
    (d : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ → ℤ) (F : ℤ[X]),
      F ≠ 0 → F.natDegree ≤ d →
      (∀ n ∈ Icc (1 : ℤ) N, F.eval n ≠ 0 → log (F.eval n).natAbs ≤ D*log N) →
      (∀ p ∈ band ((N : ℝ)^α) ((N : ℝ)^((α+β)/2)), (p : ℤ) ∣ F.eval (a p)) →
      c*N ≤ sievedCard N a ((N : ℝ)^α) ((N : ℝ)^β) := by
  let γ := (α+β)/2
  have ag : α < γ := by dsimp [γ]; linarith
  have gb : γ < β := by dsimp [γ]; linarith
  obtain ⟨κ,kp,hm⟩ := power_band ha ag
  refine ⟨κ/(2*D),div_pos kp (by positivity),?_⟩
  have grow := (tendsto_rpow_atTop (by linarith : 0 < 1-γ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hm,
    grow.eventually_ge_atTop (2 * ((d:ℝ)+1))] with N hn mass big
  intro a F nz degree height fit
  let x : ℝ := N
  have xp : 1 < x := by dsimp [x]; exact_mod_cast (by omega : 1<N)
  have xp0 := zero_lt_one.trans xp
  have hi : x^γ < x^β := Real.rpow_lt_rpow_of_exponent_lt xp gb
  have room : 2*((d:ℝ)+1) * x^γ ≤ x := by
    have b : 2*((d:ℝ)+1) ≤ x^(1-γ) := big
    have t := mul_le_mul_of_nonneg_right b (rpow_pos_of_pos xp0 γ).le
    rwa [← rpow_add xp0, sub_add_cancel, rpow_one] at t
  apply density N (by omega) a (x^α) (x^β) F nz (band (x^α) (x^γ)) _ fit _ hD height mass
  · intro p hp
    obtain ⟨prime,hp1,hp2⟩ := (mem_band (rpow_pos_of_pos xp0 α).le (rpow_pos_of_pos xp0 γ).le).mp hp
    exact ⟨prime,hp1.le,hp2.trans_lt hi⟩
  · intro p hp
    have m := ((mem_band (rpow_pos_of_pos xp0 α).le (rpow_pos_of_pos xp0 γ).le).mp hp).2.2
    apply le_trans _ room
    have z : (F.natDegree : ℝ) ≤ d := by exact_mod_cast degree
    gcongr

end Green43AlgebraicPowerSieve

#print axioms Green43AlgebraicPowerSieve.power_windows
