import MinModulusPoissonSieve
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact Poisson point probabilities for all alternative profiles of a uniform residue tuple. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

open Filter Finset RandomValidity
open scoped Topology

noncomputable def pointFraction (t n p : ℕ) [Fact p.Prime] : ℝ := by
  classical exact (((univ : Finset (Fin n → ZMod p)).filter (fun x => (collisions x).card=t)).card:ℝ) / (p:ℝ)^n

noncomputable def partialAverage (t L n p : ℕ) [Fact p.Prime] : ℝ :=
  ∑ j ∈ range (L+1), coefficient t j * factorialMoment (t+j) n p

theorem averaged_bounds (t m n p : ℕ) [Fact p.Prime] :
    partialAverage t (2*m+1) n p ≤ pointFraction t n p ∧
      pointFraction t n p ≤ partialAverage t (2*m) n p := by
  classical
  let D : (Fin n → ZMod p) → ℕ := fun x => (collisions x).card
  have sumA (L) : partialAverage t L n p =
      (∑ x, truncation t L (D x))/(p:ℝ)^n := by
    unfold partialAverage factorialMoment truncation
    rw [sum_comm (s:=univ) (t:=range (L+1)),sum_div]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    ring
  have sumP : pointFraction t n p =
      (∑ x, if D x=t then (1:ℝ) else 0)/(p:ℝ)^n := by simp [pointFraction, D, sum_boole]
  rw [sumA,sumA,sumP]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun x _ => (truncated_point_bounds t (D x) m).1) (by positivity),
    div_le_div_of_nonneg_right (sum_le_sum fun x _ => (truncated_point_bounds t (D x) m).2) (by positivity)⟩

noncomputable def partialLaw (t L : ℕ) (rate : ℝ) : ℝ :=
  ∑ j ∈ range (L+1), coefficient t j * rate^(t+j)

theorem partial_limit (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) (t L : ℕ) :
    Tendsto (fun n => @partialAverage t L n (p n).val ⟨(p n).prop⟩) atTop (𝓝 (partialLaw t L rate)) :=
  tendsto_finsetSum _ fun j _ => (moment_limit p h (t+j)).const_mul (coefficient t j)

theorem exponential_limit (t : ℕ) (rate : ℝ) :
    Tendsto (fun L : ℕ => partialLaw t L rate) atTop (𝓝 ((rate^t/t.factorial)*Real.exp (-rate))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-rate)).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at h
  have lim := (h.comp (tendsto_add_atTop_nat 1)).const_mul (rate^t/t.factorial)
  apply lim.congr
  intro m
  change _ * (∑ j ∈ range (m+1), (-rate)^j / (j.factorial:ℝ)) = partialLaw t m rate
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [neg_pow,pow_add]
  unfold coefficient
  ring

theorem point_limit (p : ℕ → Nat.Primes) {rate : ℝ}
    (h : Tendsto (fun n => (scale n:ℝ)/(p n).val) atTop (𝓝 rate)) (t : ℕ) :
    Tendsto (fun n => @pointFraction t n (p n).val ⟨(p n).prop⟩) atTop
      (𝓝 ((rate^t/t.factorial)*Real.exp (-rate))) := by
  have parity (b : ℕ) : Tendsto (fun m : ℕ => 2*m+b) atTop atTop :=
    tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2*m+b) tendsto_id
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨m,hm⟩ := (((exponential_limit t rate).comp (parity 1)).eventually_const_lt ha).exists
    filter_upwards [(partial_limit p h t (2*m+1)).eventually_const_lt hm] with n hn
    exact hn.trans_le (@averaged_bounds t m n (p n).val ⟨(p n).prop⟩).1
  · intro b hb
    obtain ⟨m,hm⟩ := (((exponential_limit t rate).comp (parity 0)).eventually_lt_const hb).exists
    simp only [Function.comp_apply,add_zero] at hm
    filter_upwards [(partial_limit p h t (2*m)).eventually_lt_const hm] with n hn
    exact lt_of_le_of_lt (@averaged_bounds t m n (p n).val ⟨(p n).prop⟩).2 hn

#print axioms Arxiv.«2607.08366».CriticalProfiles.averaged_bounds
#print axioms Arxiv.«2607.08366».CriticalProfiles.partial_limit
#print axioms Arxiv.«2607.08366».CriticalProfiles.exponential_limit
#print axioms Arxiv.«2607.08366».CriticalProfiles.point_limit

end Arxiv.«2607.08366».CriticalProfiles
