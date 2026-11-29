import CunninghamThreeFactorMultiplicity
import CunninghamSuccessorProgressionCount

/-! Loss from companions divisible by the square of a marked prime. -/
namespace CunninghamChain.ThreeFactor
open LinearPrefix Finset Real
open scoped Classical
noncomputable section

def squareSeeds (first : Bool) (x q : ℕ) := (seeds first x).filter fun p => q^2∣next first p

private theorem seed_le {first : Bool} {x p : ℕ} (h : p∈seeds first x) : p≤x :=
  Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp h).1)

private theorem next_le {first : Bool} {x p : ℕ} (h : p∈seeds first x) : next first p≤2*x+1 := by
  have bound := seed_le h
  cases first <;> simp [next] <;> omega

theorem square_seed_card (first : Bool) (x q z : ℕ) (zp : 0<z) (hz : z≤q) :
    (squareSeeds first x q).card ≤ (2*x+1)/z^2+1 := by
  let f := fun p => next first p/q^2
  have maps : Set.MapsTo f (squareSeeds first x q : Set ℕ) (range ((2*x+1)/z^2+1)) := by
    intro p hp
    have hi := next_le (mem_filter.mp hp).1
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right hi).trans
      (Nat.div_le_div_left (Nat.pow_le_pow_left hz 2) (pow_pos zp 2)))
  have inj : Set.InjOn f (squareSeeds first x q : Set ℕ) := by
    intro p hp r hr eq
    have hp' := mem_filter.mp hp
    have hr' := mem_filter.mp hr
    have a := (mem_filter.mp hp'.1).2.1.pos
    have b := (mem_filter.mp hr'.1).2.1.pos
    have same := congrArg (fun i : ℕ => i*q^2) eq
    change (next first p/q^2)*q^2=(next first r/q^2)*q^2 at same
    rw [Nat.div_mul_cancel hp'.2,Nat.div_mul_cancel hr'.2] at same
    cases first <;> simp [next] at same <;> omega
  simpa using card_le_card_of_injOn f maps inj

/-- A crude interval estimate suffices for the three fixed power bands. -/
theorem square_band_mass (first : Bool) (x h a b : ℕ) (hp : 0<h) :
    (∑ q∈band h a b, ∑ p∈squareSeeds first x q,log p) ≤
      (h^b:ℕ)*( ((2*x+1)/(h^a)^2+1:ℕ):ℝ)*log x := by
  have lx := log_natCast_nonneg x
  have cost (q : ℕ) (hq : q∈band h a b) :
      (∑ p∈squareSeeds first x q,log p) ≤ (((2*x+1)/(h^a)^2+1:ℕ):ℝ)*log x := calc
    _ ≤ ∑ _p∈squareSeeds first x q,log x := sum_le_sum fun p mem => by
      have hs := (mem_filter.mp mem).1
      exact log_le_log (Nat.cast_pos.mpr (mem_filter.mp hs).2.1.pos) (by exact_mod_cast seed_le hs)
    _ = ((squareSeeds first x q).card:ℝ)*log x := by simp
    _ ≤ _ := by
      have count := square_seed_card first x q (h^a) (pow_pos hp _) ((mem_band hp).mp hq).2.1
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) lx
  have cb : (band h a b).card≤h^b := by
    have inc : band h a b ⊆ range (h^b) := fun q hq => mem_range.mpr ((mem_band hp).mp hq).2.2
    simpa using card_le_card inc
  calc
    _ ≤ ∑ _q∈band h a b, (((2*x+1)/(h^a)^2+1:ℕ):ℝ)*log x := sum_le_sum cost
    _ = ((band h a b).card:ℝ)*((((2*x+1)/(h^a)^2+1:ℕ):ℝ)*log x) := by simp
    _ ≤ _ := by rw [mul_assoc]; gcongr

#print axioms square_seed_card
#print axioms square_band_mass
end
end CunninghamChain.ThreeFactor
