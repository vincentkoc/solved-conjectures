import Green51ConditionalRootSpectrum

/-! # A uniform upper count for squarefree products of a fixed number of primes -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Real Green51PrimeTupleSpectra Green51RootSizeSieve
open scoped Classical Topology BigOperators

theorem population_harmonic {r X : ℕ} (rp : 0<r) (two : 2≤X) :
    harmonic (population r X) ≤ (mass X)^r := by
  have v := raw_test (X:=X) rp (fun _ => True)
  simpa [population, total _ (weight_total two)] using v

theorem population_columns (r X Y : ℕ) :
    (population (r+1) X).card ≤ Y^(r+1)+1+
      ∑ a ∈ population r X, (highPrimes X Y a).card := by
  let U := population r X
  let S := U.sigma (highPrimes X Y)
  have sub : population (r+1) X ⊆ range (Y^(r+1)+1) ∪ S.image (fun z => z.1*z.2) := by
    intro k hk
    obtain ⟨m,sf,ct⟩ := mem_filter.mp hk
    obtain ⟨a,p,eq,ap,pp,asf,act,highest⟩ := largest_fragment sf ct
    have kx := Nat.le_of_lt_succ (mem_range.mp m)
    by_cases low : p ≤ Y
    · apply mem_union_left
      apply mem_range.mpr
      have al := bounded_keys asf act (fun q mem => (highest q mem).le.trans low)
      exact Nat.lt_succ_of_le (by simpa [pow_succ,eq] using Nat.mul_le_mul al low)
    · have ax := (Nat.le_of_dvd (by rw [←eq]; exact Nat.mul_pos ap pp.pos) (eq ▸ dvd_mul_right a p)).trans kx
      have upper := (Nat.le_div_iff_mul_le ap).mpr (by simpa [mul_comm] using eq.le.trans kx)
      exact mem_union_right _ (mem_image.mpr ⟨⟨a,p⟩,mem_sigma.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ax),asf,act⟩,
          mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨upper,pp⟩,(lt_of_not_ge low).le⟩⟩,eq⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at h
  exact (h.trans (Nat.add_le_add_left (card_image_le (s:=S) (f:=fun z => z.1*z.2)) _)).trans_eq (by simp [S,U])

theorem population_upper (pnt : PrimeCountLaw) {r : ℕ} (rp : 0<r) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ((population (r+1) X).card:ℝ)*log X ≤ C*X*(mass X)^r := by
  obtain ⟨N,_,rates⟩ := column_cutoffs pnt
  let D : ℝ := 2*degree r
  let S : ℝ := testCutoff r + 2
  have dp : 0<D := by dsimp [D,degree]; positivity
  refine ⟨D*(2*S+2),by dsimp [S]; positivity,?_⟩
  filter_upwards [(scale_grows r).eventually (eventually_ge_atTop N),
    (scale_grows r).eventually (eventually_ge_atTop 2),eventually_ge_atTop 2,
    mass_grows.eventually (eventually_ge_atTop 1)] with X large two xp high
  let Y := scale r X
  have yl := log_nonneg (by exact_mod_cast (show 1≤Y by dsimp [Y]; omega) : (1:ℝ)≤Y)
  have small : Y^(r+1)+1≤(testCutoff r+2)*X.sqrt := by
    have w := small_error rp two
    change testCutoff r*(Y^r)^2+Y^(r+1)+1≤_ at w
    omega
  have ux : Y ≤ X := by
    have p := Nat.pow_le_pow_right (show 0<Y by dsimp [Y]; omega) (show 1≤degree r by unfold degree; omega)
    exact (by simpa using p : Y≤Y^(degree r)).trans (power_range two).1
  have lxy := log_le_log (by exact_mod_cast (show 0<Y by dsimp [Y]; omega) : (0:ℝ)<Y) (by exact_mod_cast ux : (Y:ℝ)≤X)
  have siz : ((Y^(r+1)+1:ℕ):ℝ) ≤ S*(X.sqrt:ℝ) := by dsimp only [S]; exact_mod_cast small
  have bound : ((Y^(r+1)+1:ℕ):ℝ)*log Y ≤ 2*S*X := by
    have b := mul_le_mul siz lxy yl (show 0≤S*(X.sqrt:ℝ) by dsimp [S]; positivity)
    have w := mul_le_mul_of_nonneg_left (sqrt_log (show 1≤X by omega)) (show 0≤S by dsimp [S]; positivity)
    nlinarith only [b,w]
  have cards : ((population (r+1) X).card:ℝ) ≤ ((Y^(r+1)+1:ℕ):ℝ) +
      ∑ a ∈ population r X, ((highPrimes X Y a).card:ℝ) := by exact_mod_cast population_columns r X Y
  have up := mul_le_mul_of_nonneg_right cards yl
  rw [add_mul,sum_mul] at up
  have hb : (∑ a ∈ population r X, ((highPrimes X Y a).card:ℝ)* log Y) ≤
      2*X*(mass X)^r := by
    calc
      _ ≤ ∑ a ∈ population r X, 2*(X:ℝ)*(a:ℝ)⁻¹ := sum_le_sum fun a h =>
        column_upper two (Nat.pos_of_ne_zero (mem_filter.mp h).2.1.ne_zero) (fun n hn => (rates _ (large.trans hn)).2)
      _ = 2*X*harmonic (population r X) := by rw [harmonic,mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (population_harmonic rp xp) (by positivity)
  have compare := mul_le_mul_of_nonneg_left (log_scale two (show 0<X by omega)) (show (0:ℝ)≤(population (r+1) X).card by positivity)
  change ((population (r+1) X).card:ℝ)*log X ≤ _* (D*log Y) at compare
  have key := mul_le_mul_of_nonneg_left (up.trans (add_le_add bound hb)) dp.le
  have m := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=r) high) (show (0:ℝ)≤D*(2*S)*X by dsimp [S]; positivity)
  nlinarith only [compare,key,m]

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.population_harmonic
#print axioms Green51OrdinaryPrimeSpectra.population_columns
#print axioms Green51OrdinaryPrimeSpectra.population_upper
