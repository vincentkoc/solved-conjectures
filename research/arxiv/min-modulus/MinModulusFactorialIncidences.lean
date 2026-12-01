import MinModulusDeficientDecay

/-! Count ordered systems of distinct alternate profiles by the rank of their equations. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Finset

noncomputable def collisions {n p : ℕ} (x : Fin n → ZMod p) : Finset (Fin n → ZMod p) := by
  classical exact (witnesses n p).filter fun v => ∑ j, v j*x j = 0

noncomputable def factorialMoment (k n p : ℕ) [Fact p.Prime] : ℝ :=
  (∑ x : Fin n → ZMod p, ((collisions x).card.descFactorial k : ℝ)) / (p:ℝ)^n

theorem moments_by_rows (k n p : ℕ) [Fact p.Prime] :
    factorialMoment k n p =
      ∑ v ∈ ordered k (witnesses n p), 1 / ((p:ℝ)^(Matrix.of v).rank) := by
  classical
  let O := ordered k (witnesses n p)
  have counts (x : Fin n → ZMod p) : ordered k (collisions x) =
      O.filter (fun v => x ∈ zeroFiber (Matrix.of v)) := by
    ext v
    rw [mem_filter, mem_ordered]
    have hits (i : Fin k) : v i ∈ collisions x ↔ v i ∈ witnesses n p ∧ ∑ j, v i j*x j = 0 := mem_filter
    have fiber : x ∈ zeroFiber (Matrix.of v) ↔ ∀ i, ∑ j, v i j*x j = 0 := by
      change x ∈ univ.filter _ ↔ _
      rw [mem_filter]; simp
    change _ ↔ (v ∈ ordered k (witnesses n p)) ∧ _
    rw [mem_ordered,fiber]
    simp_rw [hits,forall_and]
    tauto
  have atx (x : Fin n → ZMod p) : ((collisions x).card.descFactorial k : ℝ) =
      ∑ v ∈ O, if x ∈ zeroFiber (Matrix.of v) then (1:ℝ) else 0 := by
    rw [← ordered_card, counts]
    simp [sum_boole]
  have atv (v : Fin k → Fin n → ZMod p) :
      (∑ x : Fin n → ZMod p, if x ∈ zeroFiber (Matrix.of v) then (1:ℝ) else 0) =
        ((zeroFiber (Matrix.of v)).card : ℝ) := by simp
  simp only [factorialMoment, atx, sum_comm (s:=univ) (t:=O), atv, sum_div, fiber_fraction]
  rfl

theorem moment_bounds (k n p : ℕ) [Fact p.Prime] :
    ((witnesses n p).card.descFactorial k : ℝ)/(p:ℝ)^k ≤ factorialMoment k n p ∧
    factorialMoment k n p ≤ ((witnesses n p).card.descFactorial k : ℝ)/(p:ℝ)^k +
      ∑ r ∈ range k, ((slice k n p r).card : ℝ)/(p:ℝ)^r := by
  classical
  let O := ordered k (witnesses n p)
  let rank (v : Fin k → Fin n → ZMod p) := (Matrix.of v).rank
  have rk (v : Fin k → Fin n → ZMod p) : rank v ≤ k := by simpa [rank] using (Matrix.of v).rank_le_card_height
  have small (v) : 1/(p:ℝ)^k ≤ 1/(p:ℝ)^(rank v) := by
    have pp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    exact one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ pp (rk v))
  have single (r) : ∑ v ∈ O.filter (fun v => rank v = r), 1/(p:ℝ)^rank v =
      ((slice k n p r).card : ℝ)/(p:ℝ)^r := by
    rw [sum_congr rfl (fun v hv => congrArg (fun a : ℕ => 1/(p:ℝ)^a) (mem_filter.mp hv).2)]
    have equal : O.filter (fun v => rank v = r) = slice k n p r := rfl
    rw [sum_const,nsmul_eq_mul,equal]
    exact mul_one_div _ _
  have part : ∑ r ∈ range (k+1), ((slice k n p r).card : ℝ)/(p:ℝ)^r = factorialMoment k n p := by
    simp_rw [← single]
    rw [sum_fiberwise_of_maps_to (fun v _ => mem_range.mpr (Nat.lt_succ_of_le (rk v))),moments_by_rows]
  constructor
  · rw [moments_by_rows, ←ordered_card]
    have z := sum_le_sum (s:=O) (fun v _ => small v)
    simpa [O,rank,div_eq_mul_inv] using z
  · rw [← part,sum_range_succ,add_comm]
    apply add_le_add_left
    have le : (slice k n p k).card ≤ O.card := card_le_card (filter_subset _ _)
    change _ ≤ (ordered k (witnesses n p)).card at le
    rw [ordered_card] at le
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

#print axioms Arxiv.«2607.08366».CriticalProfiles.moments_by_rows
#print axioms Arxiv.«2607.08366».CriticalProfiles.moment_bounds

end Arxiv.«2607.08366».CriticalProfiles
