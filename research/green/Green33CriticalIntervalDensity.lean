import Green33IntervalTuranDensity
import FormalConjectures.GreensOpenProblems.«33»

/-! Uniform density loss for the ordinary bases in Green's question. -/
open Finset Filter
open scoped Pointwise Topology
namespace Green33GeometricCells
open Green33IntervalBlocks

theorem interval_fraction (q : ℕ+) {ι : Type*} [DecidableEq ι] (A : Finset (ZMod q))
    (f : ZMod q → ι) :
    ((outputs A f (anyInterval A f)).card:ℝ)/q ≤
      (6256/12514:ℝ)*((A.card:ℝ)/Real.sqrt q)^2 := by
  have cap : (12514:ℝ)*(outputs A f (anyInterval A f)).card≤6256*(A.card:ℝ)^2 := by
    exact_mod_cast uniform_interval_gap A f
  rw [div_pow,Real.sq_sqrt (by positivity),←mul_div_assoc]
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  linarith only [cap]

private theorem ratio_perturbation {r δ : ℝ} (rp : 0≤r) (pos : 0<δ)
    (near : |r-Real.sqrt 2| < min 1 (δ/4)) :
    (6256/12514:ℝ)*r^2 < 6256/6257+δ := by
  have close := (abs_lt.mp near).2
  have a := close.trans_le (min_le_left ..)
  have b := close.trans_le (min_le_right ..)
  have sq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have small : Real.sqrt 2 ≤ 3/2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have sum : r+Real.sqrt 2 ≤ 4 := by linarith
  have p := mul_le_mul_of_nonneg_right b.le (show 0≤r+Real.sqrt 2 by positivity)
  have t := mul_le_mul_of_nonneg_left sum (show 0≤δ/4 by positivity)
  nlinarith only [p,t,sq,pos]

/-- Every partition obeys the same loss, including partitions varying with q. -/
theorem critical_interval_density (q : ℕ+) {ι : Type*} [DecidableEq ι] (A : Finset (ZMod q))
    (f : ZMod q → ι) {δ : ℝ} (pos : 0<δ)
    (near : |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2| < min 1 (δ/4)) :
    ((outputs A f (anyInterval A f)).card:ℝ)/q < 6256/6257+δ :=
  (interval_fraction q A f).trans_lt (ratio_perturbation (by positivity) pos near)

/-- The exact ordinary Green witnesses may simultaneously be required to defeat
every partition into almost efficient interval sum rectangles. -/
theorem green_iff_interval_gap : (type_of% @Green33.green_33) ↔
    ∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop, ∃ A : Finset (ZMod q), A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε ∧
      ∀ (ι : Type) [DecidableEq ι] (f : ZMod q → ι),
        ((outputs A f (anyInterval A f)).card:ℝ)/q < 6256/6257+ε := by
  constructor
  · intro green ε pos
    let η := min ε (min 1 (ε/4))
    have active := green η (show 0<η by dsimp [η]; positivity)
    apply active.mono
    rintro q ⟨A,full,near⟩
    exact ⟨A,full,near.trans_le (min_le_left ..),fun _ _ f =>
      critical_interval_density q A f pos (near.trans_le (min_le_right ..))⟩
  · intro h ε pos
    apply (h ε pos).mono
    rintro q ⟨A,full,near,_⟩
    exact ⟨A,full,near⟩

#print axioms interval_fraction
#print axioms critical_interval_density
#print axioms green_iff_interval_gap
end Green33GeometricCells
