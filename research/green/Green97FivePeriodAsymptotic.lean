import Green97PeriodicMainTerm

/-! The least-prime stratum at five includes every admissible quotient degree. -/

namespace Green97FivePeriodAsymptotic

open Filter Green97 Green97PeriodicMainTerm
open scoped Topology Asymptotics

theorem least_factor_five (d : ℕ) (h : d % 6 = 1 ∨ d % 6 = 5) : (d*5).minFac = 5 := by
  have hpos : 0 < d := by omega
  have hp := Nat.minFac_prime (by omega : d*5 ≠ 1)
  have hlo := hp.two_le
  have hhi : (d*5).minFac ≤ 5 := Nat.minFac_le_of_dvd (by decide) (dvd_mul_left _ _)
  have hv := Nat.minFac_dvd (d*5)
  generalize he : (d*5).minFac = p at hp hlo hhi hv ⊢
  interval_cases p <;> first | rfl | omega

theorem layer_five : leastPrimeLayer 5 = toroidalDegrees := by
  apply inf_eq_left.mpr
  rw [Filter.le_principal_iff]
  apply (show toroidalDegrees ≤ Filter.principal {d : ℕ | d % 6 = 1 ∨ d % 6 = 5} from inf_le_right)
  exact Filter.mem_principal.mpr (fun d hd ↦ least_factor_five d hd)

theorem five_asymptotic (bk : type_of% @Green97.green_97.variants.bowtell_keevash) :
    (fun d ↦ (periodic (d*5) : ℝ)) ~[toroidalDegrees]
      (fun d ↦ ((2 * (numToroidalQueens d * 5^d) : ℕ) : ℝ)) := by
  have h := periodic_asymptotic (p := 5) (by decide) (by decide) bk
  rw [layer_five] at h
  exact h

end Green97FivePeriodAsymptotic
