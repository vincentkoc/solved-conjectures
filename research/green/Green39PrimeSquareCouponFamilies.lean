import Green39PrimeLogApproximation
import Green39SquareFactorSlice
import Green39CouponOrderFamilies
import Green39QuotientCouponScales

/-! # Critical cyclic orders that realize a prescribed first-coset window -/

open Filter Topology Real Green39PrimeLogApproximation Green39SquareFactorSlice
open Green39QuotientCouponScales Green39IsolatedQuotientOrders Green39CouponOrderFamilies

namespace Green39PrimeSquareCouponFamilies

noncomputable def smallPrime (j : ℕ) := nextPrime (j:ℝ)
noncomputable def index (c : ℝ) (j : ℕ) := nextPrime (exp (sqrt (smallPrime j)-c))
noncomputable def fibreSize (c : ℝ) (j : ℕ) := index c j*smallPrime j
noncomputable def sampleSize (c : ℝ) (j : ℕ) := sample (index c j) (smallPrime j)

theorem small_grows : Tendsto smallPrime atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro j
  exact_mod_cast (prime_spec (j:ℝ)).2.le

theorem indices (c : ℝ) :
    Tendsto (fun j => sqrt (smallPrime j:ℝ)-c) atTop atTop ∧ Tendsto (index c) atTop atTop := by
  have top := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp small_grows)
  have shift : Tendsto (fun j => sqrt (smallPrime j:ℝ)-c) atTop atTop :=
    tendsto_atTop_add_const_right _ (-c) top
  refine ⟨shift,(tendsto_natCast_atTop_iff (R:=ℝ)).mp ?_⟩
  apply tendsto_atTop_mono _ (tendsto_exp_atTop.comp shift)
  exact fun j => (prime_spec _).2.le

theorem wide (c : ℝ) : ∀ᶠ j in atTop,2*smallPrime j < index c j := by
  have rt := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp small_grows)
  have rapid := (tendsto_exp_div_pow_atTop 2).comp rt
  filter_upwards [rapid.eventually_gt_atTop (2*exp c)] with j high
  let l := smallPrime j
  have lp : (0:ℝ) < l := by exact_mod_cast (prime_spec (j:ℝ)).1.pos
  change 2*exp c < exp (sqrt l)/(sqrt (l:ℝ))^2 at high
  rw [sq_sqrt lp.le] at high
  have product := (lt_div_iff₀ lp).mp high
  have close : exp (sqrt (l:ℝ)-c) < (index c j:ℝ) := (prime_spec _).2
  rw [exp_sub] at close
  have point := (div_lt_iff₀ (exp_pos c)).mp close
  change 2*l < index c j
  have bound : (2:ℝ)*l < index c j := by
    apply lt_of_mul_lt_mul_right (a:=exp c) _ (exp_pos c).le
    nlinarith only [product,point]
  exact_mod_cast bound

theorem window (pnt : ThetaLimit) (c : ℝ) : Window (index c) (fibreSize c) (sampleSize c) c := by
  obtain ⟨rt,qt⟩ := indices c
  have error := (log_error pnt).comp rt
  have loss := rounding (l:=smallPrime) qt
  have combined := (loss.sub error).add_const c
  simp only [sub_zero,zero_add] at combined
  refine ⟨qt,?_,?_⟩
  · exact Eventually.of_forall fun j => by
      have one : 1 ≤ smallPrime j := (prime_spec (j:ℝ)).1.pos
      simpa only [fibreSize,Nat.mul_one] using Nat.mul_le_mul_left (index c j) one
  · apply combined.congr
    intro j
    change (sample (index c j) (smallPrime j)/(index c j:ℝ)-sqrt (smallPrime j))-
      (log (index c j:ℝ)-(sqrt (smallPrime j)-c))+c=_
    unfold sampleSize
    ring

theorem geometry (c : ℝ) :
    ∀ᶠ j in atTop, (index c j).Prime ∧ (smallPrime j).Prime ∧ 2 ≤ index c j ∧
      0 < sampleSize c j ∧ sampleSize c j ≤ fibreSize c j ∧
      isolated (index c j*fibreSize c j) (sampleSize c j) (fibreSize c j) 2 := by
  filter_upwards [wide c,small_grows.eventually_ge_atTop 4] with j far large
  have qp : (index c j).Prime := (prime_spec (exp (sqrt (smallPrime j)-c))).1
  have lp : (smallPrime j).Prime := (prime_spec (j:ℝ)).1
  have legal := fit (q:=index c j) qp.pos large
  have gap : 2*(index c j*smallPrime j) < index c j*index c j := by
    rw [Nat.mul_left_comm 2 (index c j)]
    exact Nat.mul_lt_mul_of_pos_left far qp.pos
  exact ⟨qp,lp,qp.two_le,qp.pos.trans legal.1,legal.2,square_times_prime qp lp (by omega) legal.1 gap⟩

#print axioms small_grows
#print axioms indices
#print axioms wide
#print axioms window
#print axioms geometry

end Green39PrimeSquareCouponFamilies
