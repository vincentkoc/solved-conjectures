import CunninghamJonesFullDensityDegrees

/-! Uniform lower counts of primes with sufficient binary order above the square-root cutoff. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical Topology
noncomputable section

def largeOrderPrimes (L : ℕ→ℕ) (X : ℕ) := (range (X+1)).filter (sufficientOrder L)
def divisorPrimeBand (L : ℕ→ℕ) (n b : ℕ) := (largeOrderPrimes L (4^b)).filter (4^(2*n)<·)

theorem good_prime_grid {L : ℕ→ℕ} (grow : Tendsto L atTop atTop) :
    ∀ᶠ b : ℕ in atTop,4^b≤8*b*(largeOrderPrimes L (4^b)).card := by
  obtain ⟨K,all⟩ := eventually_atTop.mp ((sufficient_order_density grow).eventually_const_lt
    (by norm_num : (1:ℝ)/2<1))
  filter_upwards [eventually_ge_atTop (max K 3)] with b big
  have hb : 3≤b := (le_max_right _ _).trans big
  have high : K≤4^b := (le_max_left _ _).trans (big.trans (Nat.lt_pow_self (by decide : 1<4)).le)
  have h := all _ high
  have low := four_grid_prime_lower hb
  have pos : 0<(4^b).primeCounting := by
    by_contra! z;have : (4^b).primeCounting=0 := by omega
    rw [this,mul_zero] at low
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<4))) (Nat.eq_zero_of_le_zero low)
  change 1/2<((largeOrderPrimes L (4^b)).card:ℝ)/(4^b:ℕ).primeCounting at h
  have cmp := (lt_div_iff₀ (by exact_mod_cast pos)).mp h
  have count : (4^b).primeCounting≤2*(largeOrderPrimes L (4^b)).card := by
    exact_mod_cast (by linarith : (((4^b).primeCounting:ℕ):ℝ)≤2*((largeOrderPrimes L (4^b)).card:ℝ))
  calc _ ≤ 4*b*(4^b).primeCounting := low
       _ ≤ 4*b*(2*(largeOrderPrimes L (4^b)).card) := Nat.mul_le_mul_left _ count
       _ = _ := by ring

private theorem linear_le_four_pow {n : ℕ} (h : 8≤n) : 128*n≤4^n := by
  induction n,h using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [pow_succ];omega

theorem divisor_band_lower {L : ℕ→ℕ} (grow : Tendsto L atTop atTop) :
    ∀ᶠ n : ℕ in atTop,∀ b,3*n≤b → b≤4*n →
      4^b≤64*n*(divisorPrimeBand L n b).card := by
  obtain ⟨K,base⟩ := eventually_atTop.mp (good_prime_grid grow)
  filter_upwards [eventually_ge_atTop (max K 8)] with n large
  intro b low high
  let G := largeOrderPrimes L (4^b)
  let B := divisorPrimeBand L n b
  let X := 4^(2*n)
  have sub : G ⊆ B ∪ range (X+1) := by
    intro p hp
    by_cases h : X<p
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have cnt : G.card≤B.card+(X+1) := by simpa using (card_le_card sub).trans (card_union_le _ _)
  have raw := base b (by have := (le_max_left K 8).trans large;omega)
  change 4^b≤8*b*G.card at raw
  have start := raw.trans (Nat.mul_le_mul (show 8*b≤32*n by omega) cnt)
  have pay : 64*n*(X+1)≤4^b := by
    have xp : 1≤X := Nat.pow_pos (by decide)
    have p := linear_le_four_pow ((le_max_right _ _).trans large)
    calc _ ≤ (128*n)*X := by nlinarith only [Nat.mul_le_mul_left (64*n) xp]
         _ ≤ 4^n*X := Nat.mul_le_mul_right _ p
         _ = 4^(3*n) := by dsimp [X];rw [←pow_add];congr 1;omega
         _ ≤ _ := Nat.pow_le_pow_right (by decide) low
  change 4^b≤64*n*B.card
  nlinarith only [start,pay]

#print axioms divisor_band_lower
end
end CunninghamChain.JonesFactorCounting
