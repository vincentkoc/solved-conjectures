import CunninghamJonesSmoothFactorialComparison

/-! Counting smooth degrees above a lower binary height. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat
open scoped Classical
noncomputable section

theorem smooth_degree_count {b y X : ℕ} (S : Finset ℕ) (range : S⊆Ico 1 (X+1))
    (high : ∀ j∈S,2^b≤j) (smooth : ∀ j∈S,∀ p : ℕ,p.Prime → p∣j → p≤2^y) :
    b*S.card≤4*X*y := by
  let Y : ℕ := 2^y
  have yp : 0<Y := by dsimp [Y];positivity
  have prod : (2^b)^S.card≤∏ j∈S,j := by
    simpa using prod_le_prod' (s:=S) (f:=fun _ => 2^b) (g:=id) high
  have dv := smooth_product_divides (Y:=Y) S range smooth
  have val := Nat.le_of_dvd (Nat.pow_pos (Nat.factorial_pos Y)) dv
  have powers : 2^(b*S.card*Y)≤2^((4*X*y)*Y) := by
    calc
      _ = ((2^b)^S.card)^Y := by rw [pow_mul,pow_mul]
      _ ≤ (∏ j∈S,j)^Y := Nat.pow_le_pow_left prod _
      _ ≤ Y.factorial^(4*X) := val
      _ ≤ (Y^Y)^(4*X) := Nat.pow_le_pow_left (Nat.factorial_le_pow Y) _
      _ = _ := by change (((2:ℕ)^y)^Y)^(4*X)=_;rw [←pow_mul,←pow_mul];congr 1;ring
  exact (Nat.le_of_mul_le_mul_right ((Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp powers) yp)

#print axioms smooth_degree_count
end
end CunninghamChain.JonesFactorCounting
