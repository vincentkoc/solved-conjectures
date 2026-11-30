import Green18FiniteCommutingCornerBound

/-! # Green's naive corners under a commuting probability lower bound -/

namespace Green18PositiveCommutingProbability

open Finset Fintype Green18FiniteIndicatorMeans Green18PositiveCornerAverage

universe u

theorem inclusive {α : ℝ} (hα : 0<α) :
    ∃ (e : ℕ) (b : ℝ), 0 < b ∧ ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G]
      (A : Finset (G × G)), α*(card G:ℝ)^2 ≤ A.card →
      (commProb G:ℝ)^e * b * (card G:ℝ)^3 ≤ (Green18.numNaiveCorners A:ℝ) + A.card := by
  let η := α/2
  have hη : 0<η := by dsimp [η]; positivity
  let b := coefficient η * (α/4)
  have hb : 0<b := mul_pos (coeff_pos hη) (by positivity)
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one hb (show (1/2:ℝ)<1 by norm_num)
  rw [div_pow,one_pow] at hl
  refine ⟨(l+2).choose 2,b,hb,?_⟩
  intro G _ _ _ A hd
  apply Green18FiniteCommutingCornerBound.finite l hη A hb.le
  have hm : α ≤ mass A := by
    rw [mass_eq,Fintype.card_prod,Nat.cast_mul,le_div_iff₀ (by positivity)]
    simpa only [sq] using hd
  calc
    _ ≤ b+b := by linarith
    _ = coefficient η * (α-η) := by dsimp [b,η]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (coeff_pos hη).le

/-- The pinned, nonidentity, left-left corner count, uniform in all finite
groups with commuting probability at least the prescribed positive value. -/
theorem uniform {α ρ : ℝ} (hα : 0<α) (hρ : 0<ρ) :
    ∃ c > (0:ℝ), ∃ m₀ : ℕ, ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G]
      (A : Finset (G × G)), ρ ≤ (commProb G:ℝ) → card G ≥ m₀ →
      (A.card:ℝ) ≥ α*(card G:ℝ)^2 → (Green18.numNaiveCorners A:ℝ) ≥ c*(card G:ℝ)^3 := by
  obtain ⟨e,b,hb,h⟩ := inclusive.{u} hα
  let c := ρ^e*b/2
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨m,hm⟩ := exists_nat_ge (1/c)
  refine ⟨c,hc,m,?_⟩
  intro G _ _ _ A hG hm' ha
  let n : ℝ := card G
  have hn : 0≤n := Nat.cast_nonneg _
  have large : 1 ≤ c*n := by
    have h1 : 1/c ≤ n := hm.trans (by dsimp [n]; exact_mod_cast hm')
    simpa only [mul_comm] using (div_le_iff₀ hc).mp h1
  have ac : (A.card:ℝ) ≤ n^2 := by
    simpa only [n,sq,Fintype.card_prod,Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr A.card_le_univ
  have err : (A.card:ℝ) ≤ c*n^3 := ac.trans (by
    calc n^2 = 1*n^2 := (one_mul _).symm
         _ ≤ (c*n)*n^2 := mul_le_mul_of_nonneg_right large (sq_nonneg _)
         _ = _ := by ring)
  have cp := pow_le_pow_left₀ hρ.le hG e
  have two : 2*c*n^3 ≤ (Green18.numNaiveCorners A:ℝ)+A.card := by
    have t := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cp hb.le) (pow_nonneg hn 3)).trans (h G A ha)
    calc
      2*c*n^3 = ρ^e*b*n^3 := by dsimp [c]; ring
      _ ≤ _ := t
  linarith

end Green18PositiveCommutingProbability

#print axioms Green18PositiveCommutingProbability.inclusive
#print axioms Green18PositiveCommutingProbability.uniform
