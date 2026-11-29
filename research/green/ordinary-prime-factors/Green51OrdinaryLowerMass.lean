import Green51IntegerProductEstimates

/-! # A lower bound for the ordinary population of fully realized products -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Real Green51PrimeTupleSpectra Green51RootSizeSieve
open scoped Classical Topology BigOperators

theorem lower_mass (pnt : PrimeCountLaw) {r : ℕ} (rp : 0<r) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (X:ℝ)*(mass X)^r ≤ C * (((eligible (r+1) X).card:ℝ)*log X) := by
  obtain ⟨N,_,rates⟩ := column_cutoffs pnt
  let A := (2:ℝ)^r * (r:ℝ)^r
  have rpos : (0:ℝ)<r := by exact_mod_cast rp
  refine ⟨16*A,by dsimp [A]; positivity,?_⟩
  have tends := scale_grows r
  have mh := mass_grows.comp tends
  filter_upwards [tends.eventually (eventually_ge_atTop N),tends.eventually (eventually_ge_atTop 2),
    tends.eventually (eventually_ge_atTop (2*testCutoff r)),eventually_ge_atTop 1,
    mh.eventually (eventually_ge_atTop (4*(degree r:ℝ))),tends.eventually (abundant_harmonic rp)] with X large two big xp high ab
  let Y := scale r X
  have pos : 0 < mass Y := mass_pos two
  have bound : mass X ≤ 2*mass Y := by
    have h := mass_range two
    change 4*(degree r:ℝ) ≤ mass Y at high
    linarith
  have hpow := pow_le_pow_left₀ (mass_pos (show 2≤X by
    have h := (power_range two).1
    have v : 2≤(scale r X)^(degree r) := by
      have dp : 1≤degree r := by unfold degree; omega
      exact two.trans (by simpa using Nat.pow_le_pow_right (by omega : 0< scale r X) dp)
    omega)).le bound r
  rw [mul_pow] at hpow
  have fit (a : ℕ) (am : a ∈ eligible r (Y^r)) := room big two
    (Nat.pos_of_ne_zero (captured_square (mem_filter.mp am).2).1.ne_zero) (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp am).1))
  have column := lower_estimate two xp fit (fun n hn => (rates _ (large.trans hn)).1)
  change mass Y ^r / 2 ≤ (r:ℝ)^r * harmonic (eligible r (Y^r)) at ab
  have p2 : 0≤(2:ℝ)^r := by positivity
  have rx : 0≤(X:ℝ) := by positivity
  have key : (mass X)^r ≤ 2*A*harmonic (eligible r (Y^r)) := by
    dsimp [A]
    nlinarith only [hpow, mul_le_mul_of_nonneg_left ab p2]
  calc
    _ ≤ X*(2*A*harmonic (eligible r (Y^r))) := mul_le_mul_of_nonneg_left key rx
    _ = (16*A)*(X/8*harmonic (eligible r (Y^r))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left column (by dsimp [A]; positivity)

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.lower_mass
