import Mathlib.NumberTheory.Chebyshev

/-! Removing the primes up to the square root converts logarithmic mass to a count. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Finset Real
noncomputable section

theorem count_from_log_mass (S : Finset ℕ) (positive : ∀ p∈S,0<p) {X : ℕ} (large : 1<X) :
    (S.card:ℝ)*log X ≤ sqrt X*log X+2*(∑ p∈S,log p) := by
  classical
  let small := fun p : ℕ => (p:ℝ)≤sqrt X
  let A := S.filter small
  let B := S.filter (fun p => ¬small p)
  have sizes : A.card+B.card=S.card := card_filter_add_card_filter_not small
  have hx : (1:ℝ)<X := by exact_mod_cast large
  have lp := log_pos hx
  have ax : A⊆Icc 1 ⌊sqrt (X:ℝ)⌋₊ := by
    intro p m
    obtain ⟨m,h⟩:=mem_filter.mp m
    exact mem_Icc.mpr ⟨positive p m,Nat.le_floor h⟩
  have ac : (A.card:ℝ)≤sqrt X := by
    have le : A.card≤⌊sqrt (X:ℝ)⌋₊ := by simpa using card_le_card ax
    exact (Nat.cast_le.mpr le).trans (Nat.floor_le (sqrt_nonneg _))
  have weight (p : ℕ) (m : p∈B) : log X≤2*log p := by
    have gt : sqrt X<(p:ℝ) := lt_of_not_ge (mem_filter.mp m).2
    have l := log_le_log (sqrt_pos.mpr (by linarith : (0:ℝ)<X)) gt.le
    rw [log_sqrt (Nat.cast_nonneg _)] at l
    linarith
  have bm := sum_le_sum weight
  have rest : ∑ p∈B,log (p:ℝ)≤∑ p∈S,log (p:ℝ) := sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun p _ _ => log_natCast_nonneg p)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at bm
  rw [←sizes,Nat.cast_add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ac lp.le)
    (bm.trans (mul_le_mul_of_nonneg_left rest (by norm_num)))

#print axioms count_from_log_mass
end
end Arxiv.«2211.10788».CoindexDiscriminants
