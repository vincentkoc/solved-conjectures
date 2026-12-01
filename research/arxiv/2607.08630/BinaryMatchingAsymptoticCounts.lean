import BinaryMatchingCosetCounts
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-! The asymptotic number of matchings with fixed even minority-edge multiplicities. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial Filter
open scoped Topology

theorem normalized_choose (j : ℕ) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ)/(n:ℝ)^j) atTop (𝓝 (1/(j.factorial:ℝ))) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)*(1/(n:ℝ))) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [mul_one_div_cancel (by exact_mod_cast (show n≠0 by omega))]
  simpa [one_div,div_eq_mul_inv] using ProbabilityTheory.tendsto_choose_mul_pow_atTop j h

theorem lower_choose {j m : ℕ} (h : j < m) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ)/(n:ℝ)^m) atTop (𝓝 0) := by
  let k := m-j
  have hk : 0<k := Nat.sub_pos_of_lt h
  have van := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow k
  rw [zero_pow hk.ne'] at van
  have t := (normalized_choose j).mul van
  rw [mul_zero] at t
  apply t.congr
  intro n
  rw [show m=j+k by dsimp [k];omega,pow_add,one_div,inv_pow]
  ring

theorem binomial_limit (m : ℕ) (c : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((∑ j ∈ range (m+1), n.choose j*c j : ℕ):ℝ)/(n:ℝ)^m)
      atTop (𝓝 ((c m:ℝ)/(m.factorial:ℝ))) := by
  let l (j : ℕ) : ℝ := if j=m then c m/(m.factorial:ℝ) else 0
  have each (j : ℕ) (hj : j ∈ range (m+1)) :
      Tendsto (fun n : ℕ => ((n.choose j:ℝ)/(n:ℝ)^m)*(c j:ℝ)) atTop (𝓝 (l j)) := by
    by_cases h : j=m
    · subst j
      simpa [l,div_eq_mul_inv,mul_comm] using (normalized_choose m).mul_const (c m:ℝ)
    · have lt : j < m := by have := mem_range.mp hj;omega
      simpa [l,h] using (lower_choose lt).mul_const (c j:ℝ)
  have lim := tendsto_finsetSum (range (m+1)) each
  have limval : ∑ j ∈ range (m+1), l j = (c m:ℝ)/m.factorial := by simp [l]
  rw [limval] at lim
  apply lim.congr
  intro n
  push_cast
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  ring

theorem asymptotic_count {V : Type*} [AddCommGroup V] [Fintype V] (two : ∀ v : V, v+v=0)
    {a : V} (ha : a ≠ 0) (u : V →₀ ℕ) (valid : ∀ b ∈ u.support, b ≠ 0 ∧ b ≠ a) :
    Tendsto (fun n : ℕ => ((realizations (Fin n) a (4 • u)).card:ℝ)/(n:ℝ)^u.degree)
      atTop (𝓝 (((u.multinomial * (Fintype.card V / 4)^u.degree : ℕ):ℝ)/u.degree.factorial)) := by
  let g := translate two ha
  let w := fun f : Pairing V => directionProfile f g
  let c j := coeff (4 • u) ((activePolynomial w g)^j)
  have top : c u.degree=u.multinomial*(Fintype.card V/4)^u.degree := top_multiplicity two ha u valid
  have lim := binomial_limit u.degree c
  rw [top] at lim
  apply lim.congr
  intro n
  have h := original_binomial (I:=Fin n) two ha (4 • u)
  have size : (4 • u).degree /4 = u.degree := by simp [map_nsmul]
  simp only [Fintype.card_fin,size] at h
  rw [h]

#print axioms Arxiv.«2607.08630».ProfileCounts.binomial_limit
#print axioms Arxiv.«2607.08630».ProfileCounts.asymptotic_count

end Arxiv.«2607.08630».ProfileCounts
