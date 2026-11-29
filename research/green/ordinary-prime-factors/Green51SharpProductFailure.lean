import Green51OrdinaryForcedMass
import Green51TotalProductPopulation

/-! # Sharp probability scale for integer products missing a divisor readout -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Real Green51RootSizeSieve Green51PrimeTupleSpectra
open scoped Classical Topology BigOperators

theorem sharp_failure (pnt : PrimeCountLaw) (j : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop,
      c ≤ mass X*missing_fraction (j+2) X ∧ mass X*missing_fraction (j+2) X ≤ C := by
  obtain ⟨A,ap,lb⟩ := forced_lower pnt j
  obtain ⟨B,bp,ub⟩ := population_upper pnt (r:=j+1) (by omega)
  obtain ⟨C,cp,finish⟩ := conditional_rate pnt j
  refine ⟨(A*B)⁻¹,C,by positivity,cp,?_⟩
  filter_upwards [lb,ub,finish,eventually_ge_atTop 2] with X lo hi fr two
  let n : ℝ := (population (j+2) X).card
  let m : ℝ := (failed (j+2) X).card
  let h := mass X
  have hp : 0<h := mass_pos two
  have xp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have lg : 0<log X := log_pos (by exact_mod_cast (show 1<X by omega))
  change (X:ℝ)*h^j ≤ A*(m*log X) at lo
  change n*log X ≤ B*(X:ℝ)*h^(j+1) at hi
  have mp : 0< m := by
    by_contra hm
    have left : 0<(X:ℝ)*h^j := by positivity
    have z := mul_nonpos_of_nonneg_of_nonpos ap.le (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hm) lg.le)
    linarith only [lo,z,left]
  have pos : 0<n := by
    have count := partition (j+2) X
    dsimp only [m] at mp
    have mpos : 0<(failed (j+2) X).card := by exact_mod_cast mp
    dsimp only [n]
    exact_mod_cast (by omega : 0<(population (j+2) X).card)
  have go : n ≤ (A*B)*(h*m) := by
    apply le_of_mul_le_mul_right (a:=log X) _ lg
    rw [pow_succ h j] at hi
    nlinarith only [hi,mul_le_mul_of_nonneg_left lo (show 0≤B*h by positivity)]
  change (A*B)⁻¹ ≤ h*(m/n) ∧ h*(m/n)≤C
  constructor
  · rw [←mul_div_assoc,le_div_iff₀ pos,inv_mul_eq_div,div_le_iff₀ (mul_pos ap bp)]
    nlinarith only [go]
  · change m/n≤C/h at fr
    nlinarith only [(le_div_iff₀ hp).mp fr]

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.sharp_failure
