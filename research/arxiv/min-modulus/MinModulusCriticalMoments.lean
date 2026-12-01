import MinModulusFactorialIncidences

/-! Factorial moments of the actual number of alternative multiplicity profiles at critical prime moduli. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Filter Finset RandomValidity
open scoped Topology

theorem offset_limit (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) (k : ℕ) :
    Tendsto (fun n => (((witnesses n (p n).val).card-k : ℕ):ℝ)/(p n).val) atTop (𝓝 rate) := by
  have tiny := (polynomial_over_prime p h 0).const_mul ((k:ℝ)+1)
  simp only [pow_zero,mul_zero] at tiny
  have lim := h.sub tiny
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_modulus p h 0,eventually_ge_atTop (k+2)] with n hp hn
  have big : n+1 ≤ scale n := by
    rw [← Nat.choose_succ_self_right n,scale]
    exact Nat.choose_le_choose n (by omega)
  rw [witnesses_card (by omega : n<(p n).val),show n+n-1=2*n-1 by omega]
  change (scale n:ℝ)/(p n).val - ((k:ℝ)+1)*(1/(p n).val) = (((scale n-1-k : ℕ):ℝ)/(p n).val)
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem falling_limit (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) (k : ℕ) :
    Tendsto (fun n => ((witnesses n (p n).val).card.descFactorial k : ℝ)/((p n).val:ℝ)^k)
      atTop (𝓝 (rate^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have lim := (offset_limit p h k).mul ih
    rw [pow_succ']
    apply lim.congr
    intro n
    simp only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
    ring

theorem moment_limit (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) (k : ℕ) :
    Tendsto (fun n => @factorialMoment k n (p n).val ⟨(p n).prop⟩) atTop (𝓝 (rate^k)) := by
  have lower := falling_limit p h k
  have vanish : Tendsto (fun n => ∑ r ∈ range k,
      (@slice k n (p n).val ⟨(p n).prop⟩ r).card / ((p n).val:ℝ)^r) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range k) (fun r hr => slice_decay p h (mem_range.mp hr))
  have upper := lower.add vanish
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · exact Eventually.of_forall fun n => (@moment_bounds k n (p n).val ⟨(p n).prop⟩).1
  · exact Eventually.of_forall fun n => (@moment_bounds k n (p n).val ⟨(p n).prop⟩).2

#print axioms Arxiv.«2607.08366».CriticalProfiles.offset_limit
#print axioms Arxiv.«2607.08366».CriticalProfiles.falling_limit
#print axioms Arxiv.«2607.08366».CriticalProfiles.moment_limit

end Arxiv.«2607.08366».CriticalProfiles
