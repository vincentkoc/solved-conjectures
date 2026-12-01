import Green51SparsePowerCoverLaw
import Green51CubicExpectedCoverTime

/-! # Finite bounds for the error in the exponential cover probability -/

open scoped Pointwise

open Finset Green51FibreBalance Green51PowerOrbitOptima Green51EvenRelationCovers
open Green51CubicStoppingTimes Green51SparseOrbitCounts
open scoped Classical Topology

namespace Green51SparseCoverTime

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def loadAt (K : Type*) [Field K] [Fintype K] (m e n : ℕ) : ℝ :=
  (Fintype.card K:ℝ)*(orbit K (2^(e+m)-3)).card*rate n

theorem load_nonneg (m e n : ℕ) : 0 ≤ loadAt K m e n := by unfold loadAt rate;positivity

theorem prefix_bounds {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : ℕ → K) (e n : ℕ) :
    1-loadAt K m e n ≤ prefixChance z e n ∧
    prefixChance z e n*(1+loadAt K m e n) ≤ 1 := by
  have bounds := Green51RandomCubicWindow.original hm dim (fun i : Fin n => z i) e
  obtain ⟨a,b⟩ := bounds
  have lo := (Rat.cast_le (K:=ℝ)).mpr a
  have hi := (Rat.cast_le (K:=ℝ)).mpr b
  push_cast at lo hi
  simpa only [prefixChance,coverProbability,loadAt,rate,one_div_pow,Fintype.card_fin,
    mul_comm (Fintype.card K:ℝ)] using And.intro lo hi

theorem envelope {p x : ℝ} (xp : 0 ≤ x) (pp : 0 ≤ p) (low : 1-x ≤ p)
    (high : p*(1+x) ≤ 1) :
    |p-Real.exp (-x)| ≤ x^2/(1+x) ∧ |p-Real.exp (-x)| ≤ 1/(1+x) := by
  have den : 0 < 1+x := by linarith
  have pe := (le_div_iff₀ den).mpr high
  have el : 1-x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have eu : Real.exp (-x) ≤ 1/(1+x) := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le den (by linarith [Real.add_one_le_exp x])
  have ep := (Real.exp_pos (-x)).le
  have width : 1/(1+x)-(1-x)=x^2/(1+x) := by field_simp;ring
  constructor
  · rw [←width,abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

theorem finite_error {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : ℕ → K) (e n : ℕ) :
    let x := loadAt K m e n
    |prefixChance z e n-Real.exp (-x)| ≤ min (x^2/(1+x)) (1/(1+x)) := by
  obtain ⟨lo,hi⟩ := prefix_bounds hm dim z e n
  exact le_min_iff.mpr (envelope (load_nonneg _ _ _) (chance_unit z e n).1 lo hi)

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.loadAt
#print axioms Green51SparseCoverTime.load_nonneg
#print axioms Green51SparseCoverTime.prefix_bounds
#print axioms Green51SparseCoverTime.envelope
#print axioms Green51SparseCoverTime.finite_error
