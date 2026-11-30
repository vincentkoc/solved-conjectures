import Green51CovarianceParameters
import Green51MissingRowProducts
import Green51GraphDoubleMeanSquare

/-! # Normalizing the finite row moments by the number of functions -/

open scoped Pointwise

open Green51TypicalGraphDoubles
namespace Green51GraphDoubleCovariance

theorem diagonal_probability (q r : ℕ) (hq : 2≤q) : diagonal_total (4*r) q=
    (q:ℝ)^(4*r)*(q*(one_miss q r+(q-1)*same_miss q r)) := by
  have hn : (q:ℝ)≠0 := by exact_mod_cast (by omega : q≠0)
  have W : (q:ℝ)^(4*r)=(q^(2*r):ℝ)*(q^(2*r):ℝ) := by rw [←pow_add];congr 1;omega
  have h := power_cancel (q:ℝ) (q-1) (2*r) hn
  have j := power_cancel (q:ℝ) (q-2) (2*r) hn
  rw [diagonal_total,show (4*r)/2=2*r by omega,one_miss,same_miss,W]
  rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_sub hq,Nat.cast_one,Nat.cast_ofNat]
  linear_combination -((q:ℝ)^(2*r)*q)*h-((q:ℝ)^(2*r)*q*(q-1))*j

theorem square_probability {Y : Type*} [Fintype Y] [DecidableEq Y] (q r : ℕ) (hq : 2≤q) (eq : Fintype.card Y=q) :
    ((proper_squares Y).card:ℝ)^r=(q:ℝ)^(4*r)*cross_miss q r := by
  rw [real_square_count q hq Y eq,cross_miss,pow_mul,power_cancel]
  positivity

theorem expected_loss (s q r : ℕ) (eq : s=4*r) :
    1+((s-1:ℕ):ℝ)*q-mean_total s q=((s-1:ℕ):ℝ)*q*one_miss q r := by
  rw [mean_total,image_center,one_miss,show s/2=2*r by omega]
  by_cases hn : 0<q
  · rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one];ring
  · have hz : q=0 := by omega
    simp [hz]

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.diagonal_probability
#print axioms Green51GraphDoubleCovariance.square_probability
#print axioms Green51GraphDoubleCovariance.expected_loss
