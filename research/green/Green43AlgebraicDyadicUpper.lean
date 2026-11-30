import Green43AlgebraicResidueColumns
import Green43AlgebraicPrimeBands

/-! # An upper bound uniform over all residue assignments in the dyadic window -/

namespace Green43AlgebraicDyadicUpper

open Finset Filter Real Green43 Green43AlgebraicResidueColumns Chebyshev
open scoped Classical Topology

theorem upper (N : ℕ) (a : ℕ → ℤ) {x : ℝ} (hx : 1 ≤ x) (small : x ≤ N) :
    (sievedCard N a x (2*x) : ℝ) * log x ≤ 4*log 4*N := by
  classical
  let S := (⌊2*x⌋₊).primesLE.filter fun p : ℕ => x ≤ (p:ℝ)
  have spec {p : ℕ} (hp : p ∈ S) := mem_filter.mp hp
  have sub : sievedSet N a x (2*x) ⊆ S.biUnion (fun p => column N p (a p)) := by
    intro n hn
    obtain ⟨hnI,p,pr,pl,ph,hd⟩ := mem_filter.mp hn
    apply mem_biUnion.mpr
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by positivity)).mpr ph.le,pr⟩,pl⟩,
      mem_filter.mpr ⟨hnI,hd⟩⟩
  have total : (sievedCard N a x (2*x) : ℝ) ≤ ∑ p ∈ S, ((column N p (a p)).card : ℝ) := by
    have cnt := (card_le_card sub).trans (card_biUnion_le ..)
    exact_mod_cast cnt
  have xl : 0 < x := by linarith
  have hcol (p : ℕ) (hp : p ∈ S) : ((column N p (a p)).card : ℝ) ≤ 2*N/x := by
    obtain ⟨hpS,pl⟩ := spec hp
    have pr := (Nat.mem_primesLE.mp hpS).2
    have base := (column_bounds N p pr.pos (a p)).2
    have m := div_le_div_of_nonneg_left (Nat.cast_nonneg N) xl pl
    have h1 : 1 ≤ (N:ℝ)/x := (le_div_iff₀ xl).mpr (by simpa)
    rw [mul_div_assoc]
    linarith
  have cap : (sievedCard N a x (2*x) : ℝ) ≤ S.card*(2*N/x) := by
    simpa using total.trans (sum_le_sum hcol)
  have count : (S.card:ℝ)*log x ≤ 2*x*log 4 := by
    calc
      _ = ∑ _p ∈ S, log x := by simp
      _ ≤ ∑ p ∈ S, log p := sum_le_sum fun p hp => log_le_log xl (spec hp).2
      _ ≤ theta (2*x) := by
        rw [theta_eq_sum_primesLE]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ =>
          log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
      _ ≤ _ := by simpa [mul_comm] using theta_le_log4_mul_x (by positivity : 0 ≤ 2*x)
  have hcap := mul_le_mul_of_nonneg_right cap (log_nonneg hx)
  have hcount := mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 2*(N:ℝ)/x)
  calc
    _ ≤ (S.card:ℝ)*log x*(2*N/x) := by linarith
    _ ≤ _ := hcount
    _ = _ := by field_simp; ring

end Green43AlgebraicDyadicUpper

#print axioms Green43AlgebraicDyadicUpper.upper
