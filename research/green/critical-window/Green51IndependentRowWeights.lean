import Green51GradedMissingDirections
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! # Independent inclusion probabilities on finite binary rows -/

open scoped Pointwise

namespace Green51PoissonRows
open Finset Green51DirectionProfiles
open scoped Classical Pointwise
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rowWeight (p : ℝ) (B : Finset V) : ℝ :=
  p^B.card * (1-p)^(Fintype.card V-B.card)

noncomputable def mass (p : ℝ) (rows : Finset (Finset V)) : ℝ :=
  ∑ B∈rows,rowWeight p B

theorem weight_nonneg {p : ℝ} (lo : 0≤p) (hi : p≤1) (B : Finset V) : 0≤rowWeight p B :=
  mul_nonneg (pow_nonneg lo _) (pow_nonneg (sub_nonneg.mpr hi) _)

theorem total_mass (p : ℝ) : mass p (univ : Finset (Finset V))=1 := by
  have t := Fintype.prod_add (fun _ : V => p) (fun _ => 1-p)
  simpa [mass,rowWeight,Finset.card_compl] using t.symm

theorem mass_split (p : ℝ) (rows : Finset (Finset V)) (P : Finset V → Prop) [DecidablePred P] :
    mass p (rows.filter P) + mass p (rows.filter fun B => ¬P B)=mass p rows := by
  exact Finset.sum_filter_add_sum_filter_not ..

theorem mass_mono {p : ℝ} (lo : 0≤p) (hi : p≤1) {R S : Finset (Finset V)} (sub : R⊆S) :
    mass p R≤mass p S :=
  sum_le_sum_of_subset_of_nonneg sub fun B _ _ => weight_nonneg lo hi B

theorem large_rows_bound {p : ℝ} (lo : 0≤p) (hi : p≤1) :
    mass p (univ.filter fun B : Finset V => 3≤B.card) ≤ 2^(Fintype.card V)*p^3 := by
  let R := univ.filter fun B : Finset V => 3≤B.card
  have card : R.card≤2^(Fintype.card V) := by simpa using R.card_le_univ
  calc
    _ ≤ ∑ _B∈R, p^3 := by
      apply sum_le_sum
      intro B hB
      have b : 3≤B.card := (mem_filter.mp hB).2
      have w : p^B.card ≤ p^3 := pow_le_pow_of_le_one lo hi b
      have z : (1-p)^(Fintype.card V-B.card) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact (mul_le_of_le_one_right (pow_nonneg lo _) z).trans w
    _ = (R.card:ℝ)*p^3 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (pow_nonneg lo _)

end Green51PoissonRows

#print axioms Green51PoissonRows.rowWeight
#print axioms Green51PoissonRows.mass
#print axioms Green51PoissonRows.weight_nonneg
#print axioms Green51PoissonRows.total_mass
#print axioms Green51PoissonRows.mass_split
#print axioms Green51PoissonRows.mass_mono
#print axioms Green51PoissonRows.large_rows_bound
