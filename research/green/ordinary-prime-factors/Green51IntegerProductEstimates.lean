import Green51PrimeSampleScales
import Green51PrimeColumnRates

/-! # Ordinary counts controlled by reciprocal mass of the shorter products -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Finset Real Green51RootSizeSieve Green51PrimeTupleSpectra
open scoped Classical Topology BigOperators

theorem log_scale {r X : ℕ} (two : 2≤ scale r X) (xp : 0<X) :
    log X ≤ (2*degree r)*log (scale r X) := by
  have p := (power_range two).2
  have lt : 0 < (X:ℝ) := by exact_mod_cast xp
  have ht : (X:ℝ) ≤ (scale r X : ℝ)^(2*degree r) := by exact_mod_cast p
  have b := log_le_log lt ht
  simpa [log_pow] using b

theorem sqrt_log {X : ℕ} (xp : 1≤X) : (X.sqrt:ℝ)*log X ≤ 2*X := by
  have xr : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  let z := √(X:ℝ)
  have zp : 0<z := Real.sqrt_pos.mpr xr
  have eq : z^2 = X := Real.sq_sqrt xr.le
  have bounded : (X.sqrt:ℝ)≤z := by
    have le : (X.sqrt:ℝ)^2≤X := by exact_mod_cast Nat.sqrt_le' X
    nlinarith only [eq,le,zp]
  have logeq : log X=2*log z := by rw [←eq,log_pow]; norm_num
  have v := log_le_sub_one_of_pos zp
  have nn := log_nonneg (by exact_mod_cast xp : (1:ℝ)≤X)
  nlinarith only [mul_le_mul_of_nonneg_right bounded nn, mul_le_mul_of_nonneg_left v zp.le, congrArg (fun t : ℝ => z*t) logeq, eq,zp]

theorem lower_estimate {r X Y : ℕ} (two : 2≤Y) (xp : 1≤X)
    (rowth : ∀ a ∈ eligible r (Y^r), Y≤X/a ∧ 2*(testCutoff r*a)≤X/a)
    (rate : ∀ n ≥ Y, ((primeInterval (n/2) n).card:ℝ)*log n ≥ n/4) :
    (X:ℝ)/8 * harmonic (eligible r (Y^r)) ≤ ((eligible (r+1) X).card:ℝ)*log X := by
  let U := eligible r (Y^r)
  have card := lower_columns r X (Y^r) (fun a am => (rowth a am).2)
  have cnt : (∑ a ∈ U, ((primeInterval (X/a/2) (X/a)).card:ℝ)) ≤ (eligible (r+1) X).card := by
    exact_mod_cast card
  have lg := log_nonneg (by exact_mod_cast xp : (1:ℝ)≤X)
  apply le_trans _ (mul_le_mul_of_nonneg_right cnt lg)
  rw [sum_mul,harmonic,mul_sum]
  apply sum_le_sum
  intro a h
  have hit := (mem_filter.mp h).2
  have ap := Nat.pos_of_ne_zero (captured_square hit).1.ne_zero
  calc
    (X:ℝ)/8*(a:ℝ)⁻¹ = (X:ℝ)*(a:ℝ)⁻¹/8 := by ring
    _ ≤ _ := column_lower two ap (rowth a h).1 rate

theorem upper_estimate {r X Y : ℕ} (two : 2≤Y)
    (rate : ∀ n ≥ Y, (n.primeCounting:ℝ)*log n ≤ 2*n) :
    ((failed (r+1) X).card:ℝ)*log Y ≤
      ((testCutoff r * (Y^r)^2 + Y^(r+1) + 1:ℕ):ℝ)*log Y +
        2*X*(harmonic (failed r X) + harmonic (roughPrefix r X Y)) := by
  let U := failed r X ∪ roughPrefix r X Y
  have card : ((failed (r+1) X).card:ℝ) ≤ ((testCutoff r*(Y^r)^2+Y^(r+1)+1:ℕ):ℝ)+
      ∑ a ∈ U, ((highPrimes X Y a).card:ℝ) := by exact_mod_cast upper_columns r X Y
  have lg := log_nonneg (by exact_mod_cast (show 1≤Y by omega) : (1:ℝ)≤Y)
  apply (mul_le_mul_of_nonneg_right card lg).trans
  rw [add_mul,sum_mul]
  apply add_le_add (le_refl _)
  have all : ∀ a ∈ U, 0<a := by
    intro a h
    rcases mem_union.mp h with l|v
    · exact Nat.pos_of_ne_zero (mem_filter.mp l).2.1.ne_zero
    · exact Nat.pos_of_ne_zero (mem_filter.mp v).2.1.ne_zero
  calc
    _ ≤ ∑ a ∈ U, (2*(X:ℝ))*(a:ℝ)⁻¹ := sum_le_sum (fun a h => column_upper two (all a h) rate)
    _ = 2*X*harmonic U := by rw [harmonic,mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold harmonic U
      rw [←sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.log_scale
#print axioms Green51OrdinaryPrimeSpectra.sqrt_log
#print axioms Green51OrdinaryPrimeSpectra.lower_estimate
#print axioms Green51OrdinaryPrimeSpectra.upper_estimate
