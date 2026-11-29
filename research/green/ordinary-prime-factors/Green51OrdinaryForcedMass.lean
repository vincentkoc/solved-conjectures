import Green51ForcedSmallPrimeFailures

/-! # Lower ordinary frequency from doubling a completely realized row size -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Real Green51PrimeTupleSpectra Green51FullDivisorSpectra Green51RootSizeSieve
open scoped Classical Topology BigOperators

theorem prime_population_lower (pnt : PrimeCountLaw) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ) ≤ 4*(((eligible 1 X).card:ℝ)*log X) := by
  have low := pnt.eventually_const_lt (by norm_num : (1/2:ℝ)<1)
  filter_upwards [low,Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 20),eventually_ge_atTop 2] with X hh many two
  have inc : X.primesLE ⊆ eligible 1 X ∪ range 10 := by
    intro p h
    obtain ⟨bound,pr⟩ := Nat.mem_primesLE.mp h
    by_cases large : 10≤p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),stratum_prime pr large⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have ids := (card_le_card inc).trans (card_union_le ..)
  rw [Nat.primesLE_card_eq_primeCounting,card_range] at ids
  have ct : (X.primeCounting:ℝ) ≤ 2*(eligible 1 X).card := by exact_mod_cast (by omega : X.primeCounting ≤ 2*(eligible 1 X).card)
  have xpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have pos := log_nonneg (by exact_mod_cast (show 1≤X by omega) : (1:ℝ)≤X)
  nlinarith only [(lt_div_iff₀ xpos).mp hh,mul_le_mul_of_nonneg_right ct pos]

theorem all_lower (pnt : PrimeCountLaw) (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, (X:ℝ)*(mass X)^j ≤ C*(((eligible (j+1) X).card:ℝ)*log X) := by
  cases j with
  | zero => exact ⟨4,by norm_num,by simpa using prime_population_lower pnt⟩
  | succ j => exact lower_mass pnt (r:=j+1) (by omega)

theorem half_mass {X : ℕ} (large : 6≤X) : mass X ≤ mass (X/2)+4 := by
  let Y := X/2
  have b : 2≤Y := by dsimp [Y]; omega
  have power : X≤Y^2 := by
    have lo : 3≤Y := by dsimp [Y]; omega
    have hi : X≤2*Y+1 := by dsimp [Y]; omega
    nlinarith [Nat.mul_le_mul lo (Nat.le_refl Y)]
  have h := power_mass b power
  norm_num at h
  exact h

theorem forced_lower (pnt : PrimeCountLaw) (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      (X:ℝ)*(mass X)^j ≤ C*(((failed (j+2) X).card:ℝ)*log X) := by
  obtain ⟨A,ap,good⟩ := all_lower pnt j
  let K := 3*(2:ℝ)^j*A
  have kp : 0<K := by dsimp [K]; positivity
  have half := Nat.tendsto_div_const_atTop (by decide : 2≠0)
  have little : Tendsto (fun X : ℕ => log X / (X:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have loss := little.eventually_lt_const (show (0:ℝ)<1/(8*K) by positivity)
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [half.eventually good,(mass_grows.comp half).eventually (eventually_ge_atTop 4),
    eventually_ge_atTop 6,loss] with X oldBound h xp sm
  let Y := X/2
  have hy : (4:ℝ)≤ mass Y := h
  have hxy : mass X ≤ 2*mass Y := by linarith only [hy,half_mass xp]
  have powle := pow_le_pow_left₀ (mass_pos (show 2≤X by omega)).le hxy j
  rw [mul_pow] at powle
  have xr : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have yn : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by dsimp [Y]; omega)
  have xy : (X:ℝ)≤3*Y := by exact_mod_cast (show X≤3*Y by dsimp [Y]; omega)
  have ly := log_le_log yn (show (Y:ℝ)≤X by exact_mod_cast Nat.div_le_self X 2)
  have lg := log_nonneg (by exact_mod_cast (show 1≤X by omega) : (1:ℝ)≤X)
  have ct : ((eligible (j+1) Y).card:ℝ)≤(failed (j+2) X).card+4 := by exact_mod_cast double_column (j+1) X
  have base : (X:ℝ)*(mass X)^j ≤ K*(((failed (j+2) X).card+4)*log X) := by
    have left := mul_le_mul xy powle (pow_nonneg (mass_pos (show 2≤X by omega)).le j) (by positivity)
    have right := mul_le_mul ct ly (log_nonneg (by exact_mod_cast (show 1≤Y by dsimp [Y]; omega))) (by positivity)
    change (Y:ℝ)*(mass Y)^j ≤ A*(((eligible (j+1) Y).card:ℝ)*log Y) at oldBound
    dsimp only [K]
    nlinarith only [left, mul_le_mul_of_nonneg_left oldBound (show (0:ℝ)≤3*2^j by positivity),
      mul_le_mul_of_nonneg_left right (show (0:ℝ)≤3*2^j*A by positivity)]
  have small := (div_lt_div_iff₀ xr (show 0<8*K by positivity)).mp sm
  have one : 1 ≤ mass X := by
    have mono := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => (i:ℝ)⁻¹)
      (show Y.primesLE ⊆ X.primesLE from fun p hh => Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hh).1.trans (Nat.div_le_self X 2),(Nat.mem_primesLE.mp hh).2⟩)
      (fun _ _ _ => by positivity)
    change mass Y ≤ mass X at mono
    linarith
  have budget := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=j) one) xr.le
  nlinarith only [base,small,budget]

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.prime_population_lower
#print axioms Green51OrdinaryPrimeSpectra.all_lower
#print axioms Green51OrdinaryPrimeSpectra.half_mass
#print axioms Green51OrdinaryPrimeSpectra.forced_lower
