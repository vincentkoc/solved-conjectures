import Green51FrobeniusRandomCoverBounds

/-! # finite probability bounds in terms of dimension and multiplicative index -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem success_nonneg (u z : I → K) (e : ℕ) : 0 ≤ success u z e := by
  unfold success
  positivity

theorem effective_rank_lt (u : I → K) (i : I) (hi : u i ≠ 0) :
    effectiveRank u < Fintype.card I := by
  have total : effectiveRank u + Module.finrank F (rightMap u 0 0).range = Fintype.card I := by
    simpa [effectiveRank] using (rightMap u 0 0).range.finrank_quotient_add_finrank
  have pos := nonzero_vertical u i hi
  omega

theorem threshold {m : ℕ} (dim : Module.finrank F K = m) (hm : 2 ≤ m) (odd : Odd m)
    (u z : I → K) (nu : ∀ i, u i ≠ 0) (e : ℕ) :
    success u z e * (orbit K (2^(e+m)-3)).card ≤ (2:ℚ)^effectiveRank u ∧
    (1-success u z e) * (2:ℚ)^effectiveRank u ≤ (orbit K (2^(e+m)-3)).card := by
  let n : ℚ := (orbit K (2^(e+m)-3)).card
  let P := success u z e
  let T : ℚ := 2^effectiveRank u
  have tp : 0 < T := by dsimp [T]; positivity
  have tl : 1 ≤ T := by dsimp [T]; exact one_le_pow₀ (by norm_num)
  have ap : 0 ≤ T⁻¹ := inv_nonneg.mpr tp.le
  have al : T⁻¹ ≤ 1 := (inv_le_one₀ tp).mpr tl
  have pn : 0 ≤ P := success_nonneg u z e
  have bounds : 1-n*T⁻¹ ≤ P ∧ P*(n*T⁻¹+1-T⁻¹) ≤ 1-T⁻¹ := probability_bounds dim hm odd u z nu e
  have first : P*(n*T⁻¹) ≤ 1 := calc
    _ ≤ P*(n*T⁻¹+1-T⁻¹) := mul_le_mul_of_nonneg_left (by linarith) pn
    _ ≤ 1-T⁻¹ := bounds.2
    _ ≤ 1 := by linarith
  have second : 1-P ≤ n*T⁻¹ := by linarith [bounds.1]
  change P*n ≤ T ∧ (1-P)*T ≤ n
  constructor
  · apply (div_le_one tp).mp
    simpa only [div_eq_mul_inv, mul_assoc] using first
  · apply (le_div_iff₀ tp).mp
    simpa only [div_eq_mul_inv] using second

theorem index_bound {m : ℕ} (dim : Module.finrank F K = m) (hm : 2 ≤ m) (odd : Odd m)
    (u z : I → K) (nu : ∀ i, u i ≠ 0) (e : ℕ) :
    success u z e * (2^m-1 : ℕ) ≤
      (2:ℚ)^effectiveRank u * ((2^(e+m)-3).gcd (2^m-1) : ℕ) := by
  have field_card : Fintype.card K = 2^m := by
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card, dim]
  have lower : 4 ≤ 2^(e+m) := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2 ≤ e+m))
  have count := orbit_card (K := K) (j := 2^(e+m)-3) (by omega)
  rw [field_card] at count
  have bounds := (threshold dim hm odd u z nu e).1
  have eq : (((orbit K (2^(e+m)-3)).card : ℚ) * ((2^(e+m)-3).gcd (2^m-1) : ℕ)) = (2^m-1 : ℕ) := by
    exact_mod_cast count
  rw [← eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bounds (by positivity)

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.success_nonneg
#print axioms Green51RandomFrobeniusShears.effective_rank_lt
#print axioms Green51RandomFrobeniusShears.threshold
#print axioms Green51RandomFrobeniusShears.index_bound
