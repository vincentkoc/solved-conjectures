import GowersLongAllGridGrowth
import GowersLongProbabilityTests

/-! # Quantitative consequences of a strictly positive entropy defect -/

open Finset Real Filter
open scoped Topology
namespace Arxiv.«1609.08688».TypeClasses

theorem defect_entropy_identity {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {k : ℕ} (t : A → Fin 3 → B) (v : Fin k → A) :
    entropyDefect t v = 2*wordEntropy v - marginalEntropy t v := by
  simp only [entropyDefect,wordEntropy,marginalEntropy,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

/-- The unconditional squared-size upper bound limits every weighted growth exponent. -/
theorem universal_entropy_bound {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A]
    [LinearOrder B] {k : ℕ} (t : A → Fin 3 → B) (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    (v : Fin k → A) : 3*wordEntropy v ≤ 2*marginalEntropy t v := by
  by_contra! h
  obtain ⟨r,hr⟩ := (exponent_witness t ht v 2 h).exists
  let N := typeModulus t (repeatWord r v)
  have hi : (N:ℝ)^2 < maximalLength N := by simpa only [Real.rpow_two] using hr
  exact (not_lt_of_ge (by exact_mod_cast maximalLength_le N)) hi

theorem positive_defect_all_grids {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A]
    [LinearOrder B] {k : ℕ} (t : A → Fin 3 → B) (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    (v : Fin k → A) (hd : 0 < entropyDefect t v) :
    let delta := 3*entropyDefect t v / (4*marginalEntropy t v)
    0 < delta ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^(3/2+delta) < maximalLength n := by
  have hu := universal_entropy_bound t ht v
  have iden := defect_entropy_identity t v
  have hb : 0 < marginalEntropy t v := by linarith only [hd,hu,iden]
  dsimp only
  constructor
  · positivity
  · apply all_grid_exponent t ht v _ (by positivity) hb
    field_simp
    <;> nlinarith only [hd,iden]

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.defect_entropy_identity
#print axioms Arxiv.«1609.08688».TypeClasses.universal_entropy_bound
#print axioms Arxiv.«1609.08688».TypeClasses.positive_defect_all_grids
