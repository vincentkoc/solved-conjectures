import ThetaBudgetOmittedPrimes

/-! Asymptotically exact logarithmic costs for prime intervals and least-common-multiple periods. -/
namespace Arxiv.«2501.03234».ThetaPrimePeriodPrices
open Finset Filter Topology Real ThetaNaturalPrimeMeans ThetaPrimeDensity ThetaBudgetOmittedPrimes ThetaPeriodPrimeExchange
noncomputable section

theorem shift {f : ℕ → ℝ} (H : Tendsto (fun n : ℕ => f n/n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => f (n+1)/n) atTop (𝓝 1) := by
  have r : Tendsto (fun n : ℕ => 1+1/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have t := (H.comp (tendsto_add_atTop_nat 1)).mul r
  rw [mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change (f (n+1)/((n+1:ℕ):ℝ))*(1+1/(n:ℝ))=_
  push_cast;field_simp

theorem prices (hAP : ProgressionMangoldt) (T : ℕ) :
    Tendsto (fun Y : ℕ => cost (small T Y)/Y) atTop (𝓝 1) ∧
    Tendsto (fun Y : ℕ => log (Nat.lcmUpto Y)/Y) atTop (𝓝 1) := by
  have H : Tendsto (fun n : ℕ => selectedPsi (fun _ => True) n/n) atTop (𝓝 1) := by
    simpa only [Nat.mod_one,eq_self,Nat.totient_one,Nat.cast_one,div_one] using
      (hAP (q:=1) (a:=0) le_rfl (by decide) (by decide))
  classical
  constructor
  · have L := shift (ThetaPrimeLogReciprocalTail.transfer _ H)
    let fixed := (Nat.primesLE T).filter (fun p => p < T)
    have E := L.sub (tendsto_const_div_atTop_nhds_zero_nat (cost fixed))
    rw [sub_zero] at E
    apply E.congr'
    filter_upwards [eventually_ge_atTop T] with Y hY
    have F : (Nat.primesLE Y).filter (fun p => ¬T ≤ p)=fixed := by
      ext p;by_cases hp : p.Prime
      · simp [fixed,Nat.mem_primesLE,hp];omega
      · simp [fixed,Nat.mem_primesLE,hp]
    have eq := sum_filter_add_sum_filter_not (Nat.primesLE Y) (fun p => T ≤ p) (fun p => log (p:ℝ))
    rw [F] at eq
    change (∑ j∈range (Y+1),ThetaPrimeLogReciprocalTail.b (fun _ => True) j)/(Y:ℝ)-cost fixed/Y=_
    rw [ThetaPrimeLogReciprocalTail.partial_sum,←sub_div]
    congr 1
    simpa [primeSet,small,cost] using (sub_eq_of_eq_add (eq.symm)).trans (rfl : _ = _)
  · apply (shift H).congr (fun Y => ?_)
    rw [←Chebyshev.psi_eq_log_lcmUpto]
    simp only [selectedPsi,if_true,Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast,Nat.range_succ_eq_Icc_zero]

#print axioms prices
end
end Arxiv.«2501.03234».ThetaPrimePeriodPrices
