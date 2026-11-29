import Green51GuaranteedPopularity

/-! # Integer and sampling errors relative to the uncoloured popularity threshold -/

open scoped Pointwise

open Finset Green51UnevenAddresses
namespace Green51PartitionConcentration

theorem population_range {n : ℕ} (hn : 32 ≤ n) :
    (2:ℝ)^n ≤ 2*((n:ℝ)+1)*value n 1 ∧ (value n 1:ℝ) ≤ (2:ℝ)^n := by
  classical
  have lo := lower_value hn
  have weak := Nat.mul_le_mul_right (value n 1)
    (Nat.mul_le_mul_left 2 (Nat.sub_le (n+1) (Nat.log 2 n)))
  have mem := max'_mem (levels n 1) (show (levels n 1).Nonempty from ⟨_,zero_level n 1⟩)
  have top : value n 1 < 2^n+1 := mem_range.mp (mem_filter.mp mem).1
  exact ⟨by exact_mod_cast lo.trans weak,by exact_mod_cast (Nat.le_of_lt_succ top)⟩

theorem scale_allowance {n L : ℕ} (hn : 40 ≤ n) (hl : 2 ≤ L)
    (budget : 2*L^2*(n+1)^5 ≤ 2^n) :
    3*(L:ℝ)+16*(2:ℝ)^n/((n:ℝ)+1)^2+2*(L:ℝ)^2+1 ≤ 17*(2:ℝ)^n/((n:ℝ)+1)^2 := by
  let d : ℝ := n+1
  have dd : 2 ≤ d := by dsimp [d];exact_mod_cast (show 2 ≤ n+1 by omega)
  have ll : 2 ≤ (L:ℝ) := by exact_mod_cast hl
  have bb : 2*(L:ℝ)^2*d^5 ≤ (2:ℝ)^n := by dsimp [d];exact_mod_cast budget
  have lcost : 3*(L:ℝ)+2*(L:ℝ)^2+1 ≤ 4*(L:ℝ)^2 := by
    nlinarith only [sq_nonneg ((L:ℝ)-2),ll]
  have dt : 2 ≤ d^3 := by calc
    (2:ℝ) ≤ 2^3 := by norm_num
    _ ≤ d^3 := by gcongr
  have power : (3*(L:ℝ)+2*(L:ℝ)^2+1)*d^2 ≤ (2:ℝ)^n := calc
    _ ≤ (4*(L:ℝ)^2)*d^2 := mul_le_mul_of_nonneg_right lcost (sq_nonneg d)
    _ ≤ (2*(L:ℝ)^2*d^2)*d^3 := by
      nlinarith only [mul_le_mul_of_nonneg_left dt (show 0 ≤ 2*(L:ℝ)^2*d^2 by positivity)]
    _ ≤ _ := by convert bb using 1 <;> ring
  have aux := (le_div_iff₀ (sq_pos_of_pos (by linarith only [dd] : 0<d))).mpr power
  change 3*(L:ℝ)+16*(2:ℝ)^n/d^2+2*(L:ℝ)^2+1 ≤ 17*(2:ℝ)^n/d^2
  simp only [mul_div_assoc] at ⊢
  linarith only [aux]

theorem allowance_below_population {n : ℕ} (hn : 40 ≤ n) :
    17*(2:ℝ)^n/((n:ℝ)+1)^2 ≤ value n 1 := by
  let d : ℝ := n+1
  have hd : 34 ≤ d := by dsimp [d];exact_mod_cast (show 34≤n+1 by omega)
  have low := (population_range (by omega : 32≤n)).1
  change (2:ℝ)^n ≤ 2*d*value n 1 at low
  change 17*(2:ℝ)^n/d^2 ≤ value n 1
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith only [hd] : 0<d))).mpr
  nlinarith only [low,mul_le_mul_of_nonneg_right hd
    (show 0≤d*(value n 1:ℝ) by dsimp [d];positivity)]

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.population_range
#print axioms Green51PartitionConcentration.scale_allowance
#print axioms Green51PartitionConcentration.allowance_below_population
