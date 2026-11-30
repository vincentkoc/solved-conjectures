import BetrothedFiniteDensity

/-! A summable bound for the positive integers absorbed by large square divisors. -/
namespace BetrothedNumbers.ParitySieve

open Finset

theorem square_reciprocal_cutoff {ε : ℝ} (pos : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ S : Finset ℕ, (∀ q∈S, D < q) →
      ∑ q∈S, ((q:ℝ)^2)⁻¹ ≤ ε := by
  classical
  have sum : Summable (fun q : ℕ => ((q:ℝ)^2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  obtain ⟨T,tail⟩ := summable_iff_vanishing_norm.mp sum ε pos
  refine ⟨max 2 (T.sup id),le_max_left ..,?_⟩
  intro S large
  have disj : Disjoint S T := disjoint_left.mpr (by
    intro q hq ht
    have lo : q ≤ T.sup id := le_sup (f:=id) ht
    have hi := large q hq
    omega)
  have h := (tail S disj).le
  rwa [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => by positivity))] at h

theorem square_hits_count (S : Finset ℕ) (N : ℕ) :
    ((sample (fun n => n≠0 ∧ ∃ q∈S,q^2∣n) N).card:ℝ) ≤
      (N:ℝ)*∑ q∈S, ((q:ℝ)^2)⁻¹ := by
  classical
  let A (q : ℕ) := (range N.succ).filter (fun k => k≠0 ∧ q^2∣k)
  have sub : sample (fun n => n≠0 ∧ ∃ q∈S,q^2∣n) N ⊆ S.biUnion A := by
    intro n hn
    obtain ⟨lo,nz,q,hq,div⟩ := mem_sample.mp hn
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_range.mpr (by omega),nz,div⟩⟩
  have sizes : (sample (fun n => n≠0 ∧ ∃ q∈S,q^2∣n) N).card ≤ ∑ q∈S, N/q^2 := by
    simpa only [A,Nat.card_multiples'] using (card_le_card sub).trans (card_biUnion_le)
  have real := Nat.cast_le (α:=ℝ).mpr sizes
  push_cast only [Nat.cast_sum] at real
  apply real.trans
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  simpa only [div_eq_mul_inv,Nat.cast_pow] using (Nat.cast_div_le (α:=ℝ) : ((N/q^2:ℕ):ℝ) ≤ (N:ℝ)/(q^2:ℕ))

#print axioms BetrothedNumbers.ParitySieve.square_reciprocal_cutoff
#print axioms BetrothedNumbers.ParitySieve.square_hits_count

end BetrothedNumbers.ParitySieve
