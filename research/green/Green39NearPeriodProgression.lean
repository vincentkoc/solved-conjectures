import Green39DenseStepDifferences
import Green39LowDoublingScale
import Green39CentralWindowThreshold

/-! # Finite approximation by a set with few cyclic ends -/

open Finset Green39ProgressionErosion Green39WindowDisagreement Green39TemplateLossProfile
open Green39LowDoublingScale Green39CentralWindowThreshold
open scoped Classical Pointwise

namespace Green39NearPeriodProgression

/-- Starting with many effective periods, one common nonzero direction locates the
periods and approximates the original set. All length, boundary and error budgets
are explicit in the scale parameter N. -/
theorem finite : ∃ ξ : ℝ, 0 < ξ ∧ ∀ (p : ℕ) [NeZero p], p.Prime →
    ∀ (T : Finset (ZMod p)) (L N : ℕ), 0 ∈ near T L →
    40 ≤ (near T L).card → 2*(2^N*L) ≤ T.card → 2*T.card ≤ p →
    200*L < (50+N)*(near T L).card → ((4*(2^N*L):ℕ):ℝ) ≤ ξ*p →
    ∃ d : ZMod p, d≠0 ∧ ∃ (x : ZMod p) (length n : ℕ) (S : Finset (ZMod p)),
      near T L ⊆ x +ᵥ interval d length ∧ length ≤ 8*(2^N*L) ∧
      0<n ∧ (near T L).card ≤ 40*n ∧
      (∀ i ≤ 4*n, (ends T (i • d)).card ≤ 2*(2^N*L)) ∧
      n*(ends S d).card ≤ 2^N*L ∧ (edits T S).card ≤ 16*(2^N*L) := by
  obtain ⟨ξ,pos,inv⟩ := Green39PrimeInverseProgression.sparse
  refine ⟨ξ,pos,?_⟩
  intro p inst hp T L N hz fat room fit density sparse
  obtain ⟨j,hj,B,sub,nearB,size,dbl⟩ := find_scale hp T hz room fit density
  have mass := card_le_card sub
  have small : (B.card:ℝ) ≤ ξ*p := (show (B.card:ℝ) ≤ (4*(2^N*L):ℕ) by exact_mod_cast size).trans sparse
  obtain ⟨x,d,nz,len,inside,bound⟩ := inv p hp B (by omega) small dbl
  let n := B.card/20
  have posn : 0<n := by dsimp [n]; omega
  have keep : B.card ≤ 40*n := by dsimp [n]; omega
  have room' {i : ℕ} (hi : i ≤ 4*n) : len+i < 2*B.card := by dsimp [n] at hi; omega
  have loss (i : ℕ) (hi : i ≤ 4*n) : (ends T (i • d)).card ≤ 2*(2^N*L) := by
    refine (Green39DenseStepDifferences.loss inside (room' hi) nearB).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj.le))
  obtain ⟨S,endsBound,editBound⟩ := approximate T d posn loss
  refine ⟨d,nz,x,len,n,S,sub.trans inside,by omega,posn,mass.trans keep,loss,?_,?_⟩
  · rw [Nat.mul_assoc] at endsBound
    omega
  · omega

#print axioms finite

end Green39NearPeriodProgression
