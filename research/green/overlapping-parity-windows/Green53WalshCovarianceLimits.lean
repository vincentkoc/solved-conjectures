import Green53WalshCovarianceForms
import Mathlib.Topology.Sequences

/-! # Compactness and quadratic forms of parity covariance matrices -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Filter Topology Matrix
variable {I : Type*} [Fintype I]

theorem quadratic_tendsto (M : ℕ → Matrix I I ℝ) (S : Matrix I I ℝ)
    (entries : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (S i j))) (x:I → ℝ) :
    Tendsto (fun n => x ⬝ᵥ (M n *ᵥ x)) atTop (𝓝 (x ⬝ᵥ (S *ᵥ x))) := by
  simp only [dotProduct,Matrix.mulVec]
  apply tendsto_finsetSum
  intro i _
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro j _
  exact (entries i j).mul_const _

theorem limiting_positive (M : ℕ → Matrix I I ℝ) (S : Matrix I I ℝ)
    (entries : ∀ i j,Tendsto (fun n => M n i j) atTop (𝓝 (S i j))) (pos : ∀ n,(M n).PosSemidef) :
    S.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial]
    apply tendsto_nhds_unique (entries j i)
    apply Filter.Tendsto.congr' _ (entries i j)
    filter_upwards with n
    have e := congrFun (congrFun (pos n).isHermitian i) j
    simpa only [Matrix.conjTranspose_apply,star_trivial] using e.symm
  · intro x
    simp only [star_trivial]
    apply ge_of_tendsto' (quadratic_tendsto M S entries x)
    intro n
    simpa only [star_trivial] using (pos n).dotProduct_mulVec_nonneg x

theorem bounded_subsequence (M : ℕ → Matrix I I ℝ) (C:ℝ)
    (bound : ∀ᶠ n in atTop,∀ i j,|M n i j|≤C) :
    ∃ S : Matrix I I ℝ, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ i j,Tendsto (fun n => M (f n) i j) atTop (𝓝 (S i j)) := by
  let a : I → I → ℝ := fun _ _ => -C
  let b : I → I → ℝ := fun _ _ => C
  have often : ∃ᶠ n in atTop, (M n : I → I → ℝ)∈Set.Icc a b := by
    apply Filter.Eventually.frequently
    filter_upwards [bound] with n hn
    exact ⟨fun i j => (abs_le.mp (hn i j)).1,fun i j => (abs_le.mp (hn i j)).2⟩
  obtain ⟨S,_,f,hf,lim⟩ := (isCompact_Icc (a:=a) (b:=b)).tendsto_subseq' often
  exact ⟨S,f,hf,fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) j⟩
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.quadratic_tendsto
#print axioms Green53CorrelatedReadings.limiting_positive
#print axioms Green53CorrelatedReadings.bounded_subsequence
