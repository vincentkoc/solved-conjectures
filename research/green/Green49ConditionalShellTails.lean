import Green49MaskedWeightTransform
import Green49OutsideShellProfile
import Green49EntropyVolumeLimits

/-! # Exponential tail tests for a block of a uniform Hamming-ball word -/

open Finset Real
open scoped Classical
namespace Green49ConditionalShellTails

open Green49CosetInformationSets Green49BallCoordinateSections Green49BinomialModeBounds
open Green49EntropyVolumeLimits Green49OutsideShellProfile Green49MaskedWeightTransform

/-- Bernoulli moments dominate uniform-ball block tests up to the `n+1` shell factor. -/
theorem moment {n r : ℕ} (rp : 0<r) (fit : 2*r≤n) (J : Finset (Fin n))
    (S : Finset (𝔽₂ n)) (sub : S ⊆ ball n r) {v a : ℝ} (vp : 0<v) (an : 0≤a)
    (test : ∀ x ∈ S, a≤v^weight ((split J x).2)) :
    (S.card:ℝ)*a ≤ (n+1:ℕ)*(volume n r:ℝ)*
      (1-(r:ℝ)/n+((r:ℝ)/n)*v)^(n-J.card) := by
  let z := (r:ℝ)/(n-r:ℕ)
  let A := 1+z
  let q := 1-(r:ℝ)/n+((r:ℝ)/n)*v
  have rr : (0:ℝ)<r := by exact_mod_cast rp
  have hr : r<n := by omega
  have np : (0:ℝ)<n := by exact_mod_cast rp.trans hr
  have rem : (0:ℝ)<(n-r:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  have zp : 0<z := div_pos rr rem
  have zle : z≤1 := (div_le_one rem).mpr (by exact_mod_cast (show r≤n-r by omega))
  have calcq : A*q=1+z*v := by
    dsimp [A,z,q]
    rw [Nat.cast_sub hr.le]
    rw [Nat.cast_sub hr.le] at rem
    field_simp [rem.ne',np.ne']
    ring
  have Ap : 0<A := by dsimp [A]; linarith
  have qp : 0<q := by
    apply pos_of_mul_pos_right (a := A) _ Ap.le
    rw [calcq]
    positivity
  have dim : J.card ≤ n := by simpa using card_le_univ J
  have transform_bound := selected_bound J S sub zp zle vp an test
  have bound : (S.card:ℝ)*z^r*a ≤ A^n*q^(n-J.card) := calc
    _ ≤ A^J.card * (1+z*v)^(n-J.card) := transform_bound
    _ = A^n*q^(n-J.card) := by
      rw [←calcq, mul_pow, ←mul_assoc, ←pow_add, Nat.add_sub_of_le dim]
  have bin : A^n ≤ ((n+1:ℕ):ℝ)*((volume n r:ℝ)*z^r) := lower hr
  apply le_of_mul_le_mul_right _ (pow_pos zp r)
  change (S.card:ℝ)*a*z^r ≤ ((n+1:ℕ):ℝ)*(volume n r:ℝ)*q^(n-J.card)*z^r
  calc
    _ = (S.card:ℝ)*z^r*a := by ring
    _ ≤ A^n*q^(n-J.card) := bound
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right bin (pow_nonneg qp.le (n-J.card))]

/-- The fraction in either outside tail obeys the same tilted binomial bound. -/
theorem tails {n r : ℕ} (rp : 0<r) (fit : 2*r≤n) (J : Finset (Fin n))
    (s : ℕ) {v : ℝ} (vp : 0<v) :
    let bound := (n+1:ℕ)*(1-(r:ℝ)/n+((r:ℝ)/n)*v)^(n-J.card)/v^s
    (v≤1 → ((lowerSet J r s).card:ℝ)/(volume n r:ℝ) ≤ bound) ∧
    (1≤v → ((upperSet J r s).card:ℝ)/(volume n r:ℝ) ≤ bound) := by
  have Vp : (0:ℝ)<volume n r := by exact_mod_cast volume_pos n r
  have pv := pow_pos vp s
  constructor
  · intro cap
    have h := moment rp fit J (lowerSet J r s) (filter_subset _ _) vp pv.le
      (fun x hx => pow_le_pow_of_le_one vp.le cap (mem_filter.mp hx).2)
    rw [div_le_div_iff₀ Vp pv]
    nlinarith only [h]
  · intro cap
    have h := moment rp fit J (upperSet J r s) (filter_subset _ _) vp pv.le
      (fun x hx => pow_le_pow_right₀ cap (Nat.le_of_lt (lt_of_not_ge (mem_filter.mp hx).2)))
    rw [div_le_div_iff₀ Vp pv]
    nlinarith only [h]

end Green49ConditionalShellTails

#print axioms Green49ConditionalShellTails.moment
#print axioms Green49ConditionalShellTails.tails
