import Green51LargePrimeHarmonic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # Cutoffs for adjoining a last prime on the ordinary integer scale -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Green51PrimeTupleSpectra
open scoped Classical BigOperators Topology

def degree (r : ℕ) := 4*(r+1)
def scale (r X : ℕ) := Nat.nthRoot (degree r) X

theorem scale_grows (r : ℕ) : Tendsto (scale r) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n^(degree r))] with X hx
  exact (Nat.le_nthRoot_iff (by unfold degree; positivity)).mpr hx

theorem power_range {r X : ℕ} (two : 2≤ scale r X) :
    (scale r X)^(degree r) ≤ X ∧ X ≤ (scale r X)^(2*degree r) := by
  have dp : degree r ≠ 0 := by unfold degree; positivity
  refine ⟨Nat.pow_nthRoot_le_iff.mpr (Or.inl dp),?_⟩
  have lt := Nat.lt_pow_nthRoot_add_one dp X
  change X < (scale r X+1)^(degree r) at lt
  have base : scale r X+1 ≤ (scale r X)^2 := by nlinarith only [two]
  exact lt.le.trans ((Nat.pow_le_pow_left base _).trans_eq (pow_mul (scale r X) 2 (degree r)).symm)

theorem room {r X a : ℕ} (big : 2*testCutoff r ≤ scale r X)
    (two : 2≤ scale r X) (pos : 0<a) (bound : a≤(scale r X)^r) :
    scale r X ≤ X/a ∧ 2*(testCutoff r*a) ≤ X/a := by
  let Y := scale r X
  have y : 0<Y := by change 0< scale r X; omega
  have budget : Y^(degree r)≤X := (power_range two).1
  have w : Y^(r+1) ≤ X :=
    (Nat.pow_le_pow_right y (show r+1≤degree r by unfold degree; omega)).trans budget
  have w' : Y^(2*r+1) ≤ X :=
    (Nat.pow_le_pow_right y (show 2*r+1≤degree r by unfold degree; omega)).trans budget
  constructor
  · apply (Nat.le_div_iff_mul_le pos).mpr
    exact (Nat.mul_le_mul_left Y bound).trans (by simpa [pow_succ,mul_comm] using w)
  · apply (Nat.le_div_iff_mul_le pos).mpr
    have inc := Nat.mul_le_mul big (Nat.mul_le_mul bound bound)
    have sq : Y*(Y^r*Y^r) ≤ X := by
      rw [show 2*r+1=r+r+1 by omega,pow_succ,pow_add] at w'
      simpa [mul_comm] using w'
    calc
      2 * (testCutoff r * a) * a = (2*testCutoff r)*(a*a) := by ring
      _ ≤ _ := inc
      _ ≤ X := sq

theorem small_error {r X : ℕ} (rp : 0<r) (two : 2≤ scale r X) :
    testCutoff r*((scale r X)^r)^2 + (scale r X)^(r+1)+1 ≤ (testCutoff r+2)*X.sqrt := by
  let Y := scale r X
  have yp : 0<Y := by change 0< scale r X; omega
  have v : Y^(2*r) ≤ X.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [←pow_add]
    exact (Nat.pow_le_pow_right yp (show 2*r+2*r≤degree r by unfold degree; omega)).trans (power_range two).1
  have one : 1≤X.sqrt := (Nat.one_le_pow _ _ yp).trans v
  have sq : (Y^r)^2 ≤ X.sqrt := by simpa [←pow_mul,Nat.mul_comm] using v
  have step := (Nat.pow_le_pow_right yp (show r+1≤2*r by omega)).trans v
  change testCutoff r*(Y^r)^2 + Y^(r+1)+1 ≤ _
  nlinarith only [Nat.mul_le_mul_left (testCutoff r) sq,step,one]

theorem power_mass {X Y e : ℕ} (two : 2 ≤ Y) (top : X ≤ Y^e) :
    mass X ≤ mass Y + 2*e := by
  have inc : X.primesLE ⊆ Y.primesLE ∪ ((Y^e).primesLE.filter (fun p => Y≤p)) := by
    intro p h
    have ⟨ub,pr⟩ := Nat.mem_primesLE.mp h
    by_cases le : p≤Y
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨le,pr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨ub.trans top,pr⟩,by omega⟩)
  have s := sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹) inc (fun _ _ _ => by positivity)
  have band := power_band_bound two e
  unfold mass
  apply s.trans
  let R := (Y^e).primesLE.filter (fun p => Y≤p)
  have join := sum_union_inter (s₁:=Y.primesLE) (s₂:=R) (f:=fun n : ℕ => (n:ℝ)⁻¹)
  have nn : (0:ℝ) ≤ ∑ p ∈ Y.primesLE ∩ R, (p:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  change (∑ p ∈ Y.primesLE ∪ R, (p:ℝ)⁻¹) ≤ (∑ p ∈ Y.primesLE, (p:ℝ)⁻¹)+_
  change (∑ p ∈ R, (p:ℝ)⁻¹) ≤ _ at band
  push_cast at top
  linarith only [join,nn,band]

theorem mass_range {r X : ℕ} (two : 2 ≤ scale r X) :
    mass X ≤ mass (scale r X) + 4*degree r := by
  have w := power_mass two (power_range two).2
  push_cast at w
  linarith

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.degree
#print axioms Green51OrdinaryPrimeSpectra.scale
#print axioms Green51OrdinaryPrimeSpectra.scale_grows
#print axioms Green51OrdinaryPrimeSpectra.power_range
#print axioms Green51OrdinaryPrimeSpectra.room
#print axioms Green51OrdinaryPrimeSpectra.small_error
#print axioms Green51OrdinaryPrimeSpectra.mass_range
#print axioms Green51OrdinaryPrimeSpectra.power_mass
