import Green51IntegerProductEstimates

/-! # Ordinary exceptional products lose one prime harmonic factor -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Real Green51PrimeTupleSpectra Green51RootSizeSieve
open scoped Classical Topology BigOperators

theorem upper_mass (pnt : PrimeCountLaw) (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ((failed (j+2) X).card:ℝ)*log X ≤ C*(X:ℝ)*(mass X)^j := by
  let r := j+1
  let D := degree r
  let F := (r:ℝ)^2*(mass (testCutoff r)+2*((r:ℝ)+1))
  let B := (r:ℝ)*(2*(2*(D:ℝ)))
  let S := (testCutoff r:ℝ)+2
  let C := 2*(D:ℝ)*(2*S+2*(F+B))
  have dm : 0<D := by dsimp [D,degree]; positivity
  have mp : 0≤ mass (testCutoff r) := sum_nonneg fun _ _ => by positivity
  have fn : 0≤F := by dsimp [F]; positivity
  have bn : 0≤B := by dsimp [B]; positivity
  refine ⟨C,by dsimp [C,S]; positivity,?_⟩
  obtain ⟨N,_,rates⟩ := column_cutoffs pnt
  have tends := scale_grows r
  filter_upwards [tends.eventually (eventually_ge_atTop N),tends.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 2,mass_grows.eventually (eventually_ge_atTop 1)] with X large two xp high
  let Y := scale r X
  have yx : Y≤X := by
    have dp : 1≤degree r := dm
    have p : Y≤Y^(degree r) := by simpa using Nat.pow_le_pow_right (show 0<Y by dsimp [Y]; omega) dp
    exact p.trans (power_range two).1
  have ylog : log (Y:ℝ) ≤ log X := log_le_log (by exact_mod_cast (show 0<Y by dsimp [Y]; omega)) (by exact_mod_cast yx)
  have yl : 0≤ log (Y:ℝ) := log_nonneg (by exact_mod_cast (show 1≤Y by dsimp [Y]; omega))
  have upper := upper_estimate (r:=r) (X:=X) two (fun n h => (rates _ (large.trans h)).2)
  have size := small_error (r:=r) (by dsimp [r]; omega) two
  have bound : (((testCutoff r*(Y^r)^2+Y^(r+1)+1):ℕ):ℝ) ≤ S*(X.sqrt:ℝ) := by dsimp only [S]; exact_mod_cast size
  have cost : (((testCutoff r*(Y^r)^2+Y^(r+1)+1):ℕ):ℝ)*log Y ≤ 2*S*X := by
    have le := mul_le_mul bound ylog yl (show 0≤S*(X.sqrt:ℝ) by dsimp [S]; positivity)
    have sq := mul_le_mul_of_nonneg_left (sqrt_log (show 1≤X by omega)) (show 0≤S by dsimp [S]; positivity)
    nlinarith only [le,sq]
  have hb : harmonic (failed r X) ≤ F*(mass X)^j := by
    simpa [r,F] using (sparse_harmonic (r:=j) xp)
  have ht : harmonic (roughPrefix r X Y) ≤ B*(mass X)^j := by
    simpa [r,B,D] using tail_bound (r:=j) xp two (power_range two).2
  have cut := log_scale two (show 0<X by omega)
  have prob : ((failed (r+1) X).card:ℝ)*log Y ≤
      2*S*X + 2*X*((F+B)*(mass X)^j) := by
    apply upper.trans
    apply add_le_add cost
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul]
    exact add_le_add hb ht
  have pos : 1≤(mass X)^j := one_le_pow₀ high
  have inc := mul_le_mul_of_nonneg_left cut (show (0:ℝ)≤(failed (r+1) X).card by positivity)
  have p2 := mul_le_mul_of_nonneg_left prob (show (0:ℝ)≤2*D by positivity)
  have extra := mul_le_mul_of_nonneg_left pos (show (0:ℝ)≤(2*(D:ℝ))*(2*S)*X by dsimp [S]; positivity)
  change ((failed (r+1) X).card:ℝ)*log X ≤ C*(X:ℝ)*(mass X)^j
  dsimp only [C]
  change _ ≤ (2*(D:ℝ))*_ * _ * _
  change log X ≤ (2*(D:ℝ))*log Y at cut
  nlinarith only [inc,p2,extra]

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.upper_mass
