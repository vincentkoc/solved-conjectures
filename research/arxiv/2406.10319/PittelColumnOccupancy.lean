import PittelChoiceMass

/-! # Exact joint avoidance probabilities for the columns in all rows -/

open scoped ENNReal
open Finset MeasureTheory
namespace Arxiv.«2406.10319».RankCollisions

abbrev Rows (n : ℕ) := Fin n → Row n
noncomputable def rowsLaw (n : ℕ) (p : unitInterval) : Measure (Rows n) :=
  Measure.pi fun _ => rowLaw n p

instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (rowsLaw n p) := by
  unfold rowsLaw; infer_instance

def absent {n : ℕ} (j : Fin n) : Set (Rows n) := {x | ∀ i, rowLabel (x i) ≠ some j}

theorem absent_family {n : ℕ} (p : unitInterval) (T : Finset (Fin n)) :
    (rowsLaw n p).real {x | ∀ j ∈ T, x ∈ absent j} = (1-T.card*(activeProb n p/n))^n := by
  let S : Set (Row n) := {x | ∀ j ∈ T, rowLabel x ≠ some j}
  have eq : {x | ∀ j ∈ T, x ∈ absent j} = Set.univ.pi (fun _ : Fin n => S) := by
    ext x
    change (∀ j ∈ T, ∀ i, rowLabel (x i) ≠ some j) ↔ ∀ i ∈ Set.univ, x i ∈ S
    constructor
    · exact fun h i _ j hj => h j hj i
    · exact fun h j hj i => h i trivial j hj
  rw [eq,rowsLaw,measureReal_def,Measure.pi_pi,prod_const,card_univ,Fintype.card_fin,
    ENNReal.toReal_pow]
  exact congrArg (fun v : ℝ => v^n) (avoid_columns p T)

theorem absent_mass {n : ℕ} (p : unitInterval) (j : Fin n) :
    (rowsLaw n p).real (absent j) = (1-activeProb n p/n)^n := by
  simpa using absent_family p {j}

theorem absent_pair {n : ℕ} (p : unitInterval) {i j : Fin n} (h : i ≠ j) :
    (rowsLaw n p).real (absent i ∩ absent j) = (1-2*(activeProb n p/n))^n := by
  have setEq : {x | ∀ k ∈ ({i,j}:Finset _), x ∈ absent k} = absent i ∩ absent j := by
    ext x; simp
  rw [← setEq,absent_family,Finset.card_pair h,Nat.cast_ofNat]

theorem absent_neg_corr {n : ℕ} (p : unitInterval) {i j : Fin n} (hne : i≠j) :
    (rowsLaw n p).real (absent i ∩ absent j) ≤ (rowsLaw n p).real (absent i)*(rowsLaw n p).real (absent j) := by
  rw [absent_pair p hne,absent_mass,absent_mass,← mul_pow]
  apply pow_le_pow_left₀
  · have prob := measureReal_nonneg (μ:=rowLaw n p) (s:={x | ∀ a ∈ ({i,j}:Finset _), rowLabel x ≠ some a})
    rwa [avoid_columns,Finset.card_pair hne,Nat.cast_ofNat] at prob
  · nlinarith only [sq_nonneg (activeProb n p/n)]

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.absent_family
#print axioms Arxiv.«2406.10319».RankCollisions.absent_mass
#print axioms Arxiv.«2406.10319».RankCollisions.absent_pair
#print axioms Arxiv.«2406.10319».RankCollisions.absent_neg_corr
