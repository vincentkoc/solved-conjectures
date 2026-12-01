import Green51WeightedSparseStoppingErrors
import Green51IndependentCoinStoppingModel

/-! # Expected waiting time and total error in the independent stopping-time approximation -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51PowerOrbitOptima Green51CubicStoppingTimes
open Green51SparseOrbitCounts
open scoped Classical Topology BigOperators

namespace Green51SparseCoverTime

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem graph_summable {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : ℕ → K) (e : ℕ) : Summable (fun n => 1-prefixChance z e n) := by
  apply Summable.of_nonneg_of_le (fun n => sub_nonneg.mpr (chance_unit z e n).2) _
    (rate_summable.mul_left (population K m e:ℝ))
  intro n
  have h := (prefix_bounds hm dim z e n).1
  rw [population_load]
  linarith

theorem finite_mean_limit {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : ℕ → K) (e : ℕ) :
    Tendsto (fun N => (∑ w : Fin N → Kˣ×K,(cappedTime z e N w:ℝ))/Fintype.card (Fin N → Kˣ×K))
      atTop (𝓝 (meanTime z e)) :=
  (graph_summable hm dim z e).hasSum.tendsto_sum_nat.congr (fun N => (expected_capped z e N).symm)

theorem absolute_summable {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : ℕ → K) (e : ℕ) : Summable (fun n => |discrepancy z m e n|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => (discrepancy_bounds hm dim z e n).1)
    (rate_summable.mul_left (population K m e:ℝ))

theorem split_sum (f : ℕ → ℝ) (s : ℕ) (hf : Summable f) :
    (∑' n,f n)=∑' b,(f (s+b)+before f s b) := by
  have late : Summable (fun b => f (s+b)) := by
    simpa only [Nat.add_comm s] using (summable_nat_add_iff s).mpr hf
  have early : Summable (before f s) := summable_of_ne_finset_zero
    (s:=range s) (fun b hb => by simp [before,show ¬b<s from fun h => hb (mem_range.mpr h)])
  rw [Summable.tsum_add late early,before_sum]
  have eq := hf.sum_add_tsum_nat_add s
  simpa only [Nat.add_comm s,add_comm (∑' b : ℕ,f (b+s))] using eq.symm

theorem expectation_error {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : ℕ → K) (e : ℕ) :
    |meanTime z e-independentMean (population K m e)| ≤ ∑' n,|discrepancy z m e n| := by
  let M := population K m e
  have graph := graph_summable hm dim z e
  have coins := independent_summable M
  have summed : Summable (fun n => (1-prefixChance z e n)-(1-independentChance M n)) := graph.sub coins
  have abs_eq (n : ℕ) : |(1-prefixChance z e n)-(1-independentChance M n)|=|discrepancy z m e n| := by
    rw [show (1-prefixChance z e n)-(1-independentChance M n)= -(discrepancy z m e n) by
      dsimp only [discrepancy,M];ring,abs_neg]
  have h := norm_tsum_le_tsum_norm (f:=fun n => (1-prefixChance z e n)-(1-independentChance M n)) summed.norm
  simpa only [Real.norm_eq_abs,Summable.tsum_sub graph coins,abs_eq,meanTime,independentMean,M] using h

universe u

theorem stopping_law {L : ℕ → Type u} [∀ i,Field (L i)] [∀ i,Fintype (L i)]
    [∀ i,CharP (L i) 2] [∀ i,Algebra F (L i)]
    (m e : ℕ → ℕ) (z : ∀ i,ℕ → L i) (grow : Tendsto m atTop atTop)
    (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (L i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (L i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (L i))
      atTop (𝓝 0)) :
    Tendsto (fun i => ∑' n,|discrepancy (z i) (m i) (e i) n|) atTop (𝓝 0) ∧
    Tendsto (fun i => meanTime (z i) (e i) - independentMean (population (L i) (m i) (e i))) atTop (𝓝 0) := by
  have half := weighted_discrepancy m e z grow hm dim thin 0
  simp only [pow_zero,one_mul] at half
  have limit : Tendsto (fun i => ∑' n,|discrepancy (z i) (m i) (e i) n|) atTop (𝓝 0) := by
    apply half.congr
    intro i
    exact (split_sum _ _ (absolute_summable (hm i) (dim i) (z i) (e i))).symm
  refine ⟨limit,?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ limit
  intro i
  exact expectation_error (hm i) (dim i) (z i) (e i)

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.graph_summable
#print axioms Green51SparseCoverTime.finite_mean_limit
#print axioms Green51SparseCoverTime.absolute_summable
#print axioms Green51SparseCoverTime.split_sum
#print axioms Green51SparseCoverTime.expectation_error
#print axioms Green51SparseCoverTime.stopping_law
