import HyperperfectLargePrimePopulation
import Mathlib.NumberTheory.SmoothNumbers

/-! # A finite bound uniform over all hyperperfect indices -/

open Finset Nat Real
namespace HyperperfectNumber.Population

noncomputable def population (X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun n ↦ ∃ k, IsHyperperfect k n

def squareMultiples (X Y : ℕ) : Finset ℕ :=
  (Ioc Y X).biUnion fun r ↦ (range (X+1)).filter fun n ↦ n ≠ 0 ∧ r^2 ∣ n

private theorem square_tail (H Z : ℕ) (hH : 0 < H) (hZ : H ≤ Z) :
    ∑ p ∈ Ioc H Z, 1/(p:ℝ)^2 ≤ 1/(H:ℝ)-1/(Z:ℝ) := by
  induction Z, hZ using Nat.le_induction with
  | base => simp
  | succ Z hZ ih =>
    rw [sum_Ioc_succ_top hZ]
    have hz : (0:ℝ) < Z := by exact_mod_cast (hH.trans_le hZ)
    push_cast
    have step : 1/((Z:ℝ)+1)^2 ≤ 1/(Z:ℝ)-1/((Z:ℝ)+1) := by
      field_simp
      nlinarith
    linarith

theorem square_count {X Y : ℕ} (hy : 0 < Y) (hxy : Y ≤ X) :
    ((squareMultiples X Y).card:ℝ) ≤ X/(Y:ℝ) := by
  have raw : (squareMultiples X Y).card ≤ ∑ r ∈ Ioc Y X,X/r^2 :=
    card_biUnion_le.trans (sum_le_sum (fun r _ ↦ (card_multiples' X (r^2)).le))
  have lifted : ((squareMultiples X Y).card:ℝ) ≤ ∑ r ∈ Ioc Y X, ((X/r^2:ℕ):ℝ) := by
    exact_mod_cast raw
  have term (r : ℕ) : ((X/r^2:ℕ):ℝ) ≤ (X:ℝ)*(1/(r:ℝ)^2) := by
    calc
      _ ≤ (X:ℝ)/((r^2:ℕ):ℝ) := Nat.cast_div_le
      _ = _ := by push_cast; ring
  calc
    _ ≤ _ := lifted
    _ ≤ _ := sum_le_sum (fun r _ ↦ term r)
    _ = (X:ℝ)*∑ r ∈ Ioc Y X, 1/(r:ℝ)^2 := by rw [mul_sum]
    _ ≤ (X:ℝ)*(1/(Y:ℝ)) := mul_le_mul_of_nonneg_left
      ((square_tail _ _ hy hxy).trans (sub_le_self _ (by positivity))) (by positivity)
    _ = _ := mul_one_div ..

theorem finite_population_bound {X Y D : ℕ} (hy : 0 < Y) (hxy : Y ≤ X)
    (bound : ∀ m ∈ Ioc 1 (X/Y), (cofactorBound m).divisors.card ≤ D) :
    ((population X).card:ℝ) ≤ (smoothNumbersUpTo X (Y+1)).card +
      (X:ℝ)/(Y:ℝ) + (X:ℝ)/(Y:ℝ)*D := by
  classical
  have sub : population X ⊆ smoothNumbersUpTo X (Y+1) ∪ squareMultiples X Y ∪ simpleProducts X Y := by
    intro n hn
    obtain ⟨hi,k,h⟩ := mem_filter.mp hn
    obtain ⟨one,size⟩ := mem_Icc.mp hi
    by_cases sm : n ∈ (Y+1).smoothNumbers
    · exact mem_union_left _ (mem_union_left _ (mem_smoothNumbersUpTo.mpr ⟨size,sm⟩))
    rw [mem_smoothNumbers'] at sm
    push Not at sm
    obtain ⟨p,hp,dvd,lt⟩ := sm
    have large : Y < p := by omega
    by_cases sq : p^2 ∣ n
    · apply mem_union_left
      apply mem_union_right
      exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨large,(le_of_dvd (by omega) dvd).trans size⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,sq⟩⟩
    · exact mem_union_right _ (mem_simpleProducts h size hp large hy dvd sq)
  have step := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  have realStep : ((population X).card:ℝ) ≤ ((smoothNumbersUpTo X (Y+1)).card:ℝ)+
      (squareMultiples X Y).card+(simpleProducts X Y).card := by exact_mod_cast step
  have last : ((simpleProducts X Y).card:ℝ) ≤ ((X/Y:ℕ):ℝ)*D := by exact_mod_cast simple_count bound
  exact realStep.trans (add_le_add (add_le_add_right (square_count hy hxy) _)
    (last.trans (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity))))

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.square_count
#print axioms HyperperfectNumber.Population.finite_population_bound
