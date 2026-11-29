import Green51ExceptionalSemiprimeCounts
import Green51ComparablePrimePairs

/-! # Positive secondary mass from products of distinct primes in two intervals -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Filter Topology Real Finset

theorem interval_product_rate (pnt : PrimeCountLaw) :
    Tendsto (fun Y : ℕ =>
      (((Y/2).primeCounting-(Y/3).primeCounting:ℕ):ℝ) * ((Y.primeCounting-(Y/2).primeCounting:ℕ):ℝ) *
        (log Y)^2/(Y:ℝ)^2) atTop (𝓝 (1/12:ℝ)) := by
  have b := dilated_count pnt (s:=2) (by decide)
  have c := dilated_count pnt (s:=3) (by decide)
  have h := (b.sub c).mul (pnt.sub b)
  norm_num at h
  convert h using 1
  funext Y
  simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,
    Nat.cast_sub (Nat.monotone_primeCounting (show Y/3≤Y/2 by omega)),
    Nat.cast_sub (Nat.monotone_primeCounting (show Y/2≤Y by omega))]
  ring

theorem sqrt_input_grows : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [eventually_ge_atTop (j*j)] with X hx
  exact Nat.le_sqrt.mpr hx

theorem secondary_positive (pnt : PrimeCountLaw) :
    ∀ᶠ X : ℕ in atTop, (1/24:ℝ) ≤ ((residualExceptions X).card:ℝ)*(log X)^2/X := by
  have low := ((interval_product_rate pnt).comp sqrt_input_grows).eventually_const_lt (by norm_num : (1/24:ℝ)<1/12)
  filter_upwards [low,sqrt_input_grows.eventually (eventually_ge_atTop 30)] with X hlo big
  let y := X.sqrt
  let P := (y/2).primeCounting-(y/3).primeCounting
  let Q := y.primeCounting-(y/2).primeCounting
  have w : (1/24:ℝ) < ((P:ℝ)*Q)*(log y)^2/(y:ℝ)^2 := hlo
  have rc : (P:ℝ)*Q≤(residualExceptions X).card := by exact_mod_cast residual_lower (Nat.sqrt_le' X) big
  have yp : (1:ℝ)<y := by exact_mod_cast (show 1<y by dsimp [y]; omega)
  have ys : (y:ℝ)^2≤X := by exact_mod_cast Nat.sqrt_le' X
  have xp : (0:ℝ)<X := by nlinarith
  have xo : (X:ℝ)≤4*(y:ℝ)^2 := by
    have h : X<(y+1)*(y+1) := Nat.lt_succ_sqrt X
    have h' : (X:ℝ)<((y:ℝ)+1)*((y:ℝ)+1) := by exact_mod_cast h
    nlinarith [mul_nonneg (show 0≤(y:ℝ)-1 by linarith) (show 0≤3*(y:ℝ)+1 by linarith)]
  have lg := log_le_log (show 0<(y:ℝ)^2 by positivity) ys
  rw [log_pow] at lg
  have ly := log_pos yp
  have co : 4*(log y)^2≤(log X)^2 := by
    nlinarith [mul_self_le_mul_self (by positivity : 0≤2*log y) (by simpa using lg : 2*log y≤log X)]
  have cmp : (log y)^2/(y:ℝ)^2 ≤ (log X)^2/(X:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) xp).mpr
    calc
      _ ≤ (log y)^2*(4*(y:ℝ)^2) := by gcongr
      _ = 4*(log y)^2*(y:ℝ)^2 := by ring
      _ ≤ _ := by gcongr
  calc
    (1/24:ℝ) ≤ ((P:ℝ)*Q)*((log y)^2/(y:ℝ)^2) := by simpa [mul_div_assoc] using w.le
    _ ≤ ((residualExceptions X).card:ℝ)*((log X)^2/(X:ℝ)) := by gcongr
    _ = _ := by ring

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.interval_product_rate
#print axioms Green51RootSizeSieve.sqrt_input_grows
#print axioms Green51RootSizeSieve.secondary_positive
