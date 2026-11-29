import Green51ThinnedSquareLaw
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # An exponential bound for two missing directions at a fixed size -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51DirectionProfiles Finset Real
open scoped Polynomial

theorem share_nonneg (r k : ℕ) : 0≤share r k := by unfold share; positivity

theorem bernoulli_bound (r k : ℕ) (hk : 0<k) (bound : k≤2*r) {p : ℝ}
    (p₀ : 0≤p) (p₁ : p<1) :
    (1-(2*r:ℝ)*p/k)*share r k ≤ (1-p^2/2)^r := by
  have h := decreasing_mix (2*r) k hk (share r) (share_nonneg r)
    (fun j h => share_antitone r h bound) p₀ p₁.le
  simpa only [Nat.cast_mul,Nat.cast_ofNat,weighted_square p₁ r] using h

theorem exponential_bound (r k : ℕ) (rp : 0<r) (hk : 0<k) (bound : k≤2*r)
    {a : ℝ} (a₀ : 0<a) (a₁ : a<1) :
    (1-a)*share r k ≤ Real.exp (-(a^2*(k:ℝ)^2/(8*r))) := by
  have pos : (0:ℝ)<r := by exact_mod_cast rp
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have le : (k:ℝ)≤2*r := by exact_mod_cast bound
  let p := a*k/(2*r)
  have p₀ : 0≤p := by dsimp [p]; positivity
  have p₁ : p<1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    exact (mul_lt_of_lt_one_left kp a₁).trans_le le
  have left : (2*r:ℝ)*p/k=a := by dsimp [p]; field_simp
  have power : (1-p^2/2)^r ≤ (Real.exp (-(p^2/2)))^r := by
    apply pow_le_pow_left₀
    · nlinarith [mul_self_lt_mul_self p₀ p₁]
    · have := Real.add_one_le_exp (-(p^2/2))
      linarith
  have eq : (r:ℝ)*(-(p^2/2))= -(a^2*(k:ℝ)^2/(8*r)) := by
    dsimp [p]
    field_simp
    ring
  rw [←Real.exp_nat_mul,eq] at power
  have h := bernoulli_bound r k hk bound p₀ p₁
  rw [left] at h
  exact h.trans power

end Green51SliceThreshold

#print axioms Green51SliceThreshold.share_nonneg
#print axioms Green51SliceThreshold.bernoulli_bound
#print axioms Green51SliceThreshold.exponential_bound
