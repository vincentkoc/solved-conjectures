import Green39CoverageBlockProduct

/-! # Fixed-size sampling lower bound for templates containing a set with few exits -/

open Finset Green39CoverageBlockProduct Green39CoveredBlockEntrance Green39SampleSizeDeviation
open Green39WeightedSubsetAverage Green39IndependentHitting Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39BlockCoverTransfer

theorem lower {p k l : ℕ} [NeZero p] (fit : k≤p) (lp : 0<l)
    (U T : Finset (ZMod p)) (sub : U⊆T) {s q : ℝ} (norm : s+q=1) (sp : 0 ≤ s) (qp : 0 ≤ q)
    (below : (p:ℝ)*s<k) (base : 0 ≤ 1-q^U.card*(1+(l:ℝ)*s*(exits U).card)) :
    (1-q^U.card*(1+(l:ℝ)*s*(exits U).card))^(p/l+1) - p*s*q/(k-p*s)^2 ≤
      chance (fun A : Finset (ZMod p) => A+T=univ) k := by
  let P := fun A : Finset (ZMod p) => A+T=univ
  have up (A B : Finset (ZMod p)) (le : A⊆B) (yes : P A) : P B := by
    apply eq_univ_of_forall
    intro x
    have h : x∈A+T := yes ▸ mem_univ _
    obtain ⟨a,ha,u,hu,e⟩ := mem_add.mp h
    exact mem_add.mpr ⟨a,le ha,u,hu,e⟩
  have implies (A : Finset (ZMod p)) (cover : A+U=univ) : P A := by
    apply eq_univ_of_forall
    intro x
    have h : x∈A+U := cover ▸ mem_univ _
    obtain ⟨a,ha,u,hu,e⟩ := mem_add.mp h
    exact mem_add.mpr ⟨a,ha,u,sub hu,e⟩
  have bern := bernoulli norm sp qp U lp base
  have mono : avg s q univ (fun A : Finset (ZMod p) => mark (A+U=univ)) ≤
      avg s q univ (fun A => mark (P A)) := by
    apply avg_mono sp qp
    intro A _
    by_cases yes : A+U=univ
    · simp [mark,yes,implies A yes]
    · simpa [mark,yes] using nonneg_mark (P A)
  have mix := (Green39ProgressionSliceSandwich.sandwich P up (by simpa only [ZMod.card] using fit)
    norm sp qp).1
  have delta : 0 < (k:ℝ)-p*s := sub_pos.mpr below
  have z := squared_tail norm sp qp (univ : Finset (ZMod p)) (fun A => k<A.card) ((k:ℝ)-p*s) (by
    intro A _ h
    rw [card_univ,ZMod.card]
    exact pow_le_pow_left₀ delta.le (sub_le_sub_right (Nat.cast_le.mpr h.le) _) _)
  rw [card_univ,ZMod.card] at z
  have loss : avg s q univ (fun A : Finset (ZMod p) => mark (k<A.card)) ≤ p*s*q/(k-p*s)^2 :=
    (le_div_iff₀ (sq_pos_of_pos delta)).mpr (by rw [mul_comm];exact z)
  change _ ≤ chance P k
  linarith only [bern,mono,mix,loss]

#print axioms lower

end Green39BlockCoverTransfer
