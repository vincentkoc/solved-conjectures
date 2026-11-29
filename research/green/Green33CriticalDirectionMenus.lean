import Green33UnitDirectionBudget
import FormalConjectures.GreensOpenProblems.«33»

/-! The Green witnesses may be required to defeat every bounded menu of
unit directions and independently chosen partitions. -/
open Finset Filter
open scoped Pointwise
namespace Green33IntervalMenus

private theorem small_square {x ε : ℝ} (hx : 0≤x) (close : |x-Real.sqrt 2|< min 1 (ε/4)) :
    x^2≤2+ε := by
  have a := (abs_lt.mp close).2.trans_le (min_le_left ..)
  have b := (abs_lt.mp close).2.trans_le (min_le_right ..)
  have sq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have small : Real.sqrt 2≤3/2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have sum : x+Real.sqrt 2≤4 := by linarith
  have ep : 0≤ε/4 := (abs_nonneg _).trans (close.le.trans (min_le_right ..))
  have p := mul_le_mul_of_nonneg_right b.le (show 0≤x+Real.sqrt 2 by positivity)
  have z := mul_le_mul_of_nonneg_left sum ep
  nlinarith only [sq,p,z]

theorem critical_menu_density (q : ℕ+) {r : ℕ} {C : Fin r → Type*} [∀ i,DecidableEq (C i)]
    (A : Finset (ZMod q)) (u : Fin r → (ZMod q)ˣ) (f : (i : Fin r) → ZMod q → C i)
    {ε : ℝ} (positive : 0<ε) (close : |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|< min 1 (ε/4)) :
    ((unitOutputs A u f).card:ℝ)/q < 1-1/(menuBudget r:ℝ)+ε := by
  let D : ℝ := menuBudget r
  have lower : 3≤ menuBudget r := Nat.le_max_left ..
  have realLower : 3≤D := by dsimp [D]; exact_mod_cast lower
  have pos : 0<D := by linarith
  let c := (D-1)/(2*D)
  have cap : (2:ℝ)*D*(unitOutputs A u f).card ≤ ((menuBudget r-1:ℕ):ℝ)*(A.card:ℝ)^2 := by
    dsimp [D]
    exact_mod_cast unit_direction_budget A u f
  rw [Nat.cast_sub (by omega : 1≤ menuBudget r),Nat.cast_one] at cap
  change 2*D*_≤(D-1)*_ at cap
  have rate : ((unitOutputs A u f).card:ℝ)/q ≤ c*((A.card:ℝ)/Real.sqrt q)^2 := by
    rw [div_pow,Real.sq_sqrt (by positivity),←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr
    rw [show c*(A.card:ℝ)^2=(D-1)*(A.card:ℝ)^2/(2*D) by dsimp [c];ring]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [cap]
  have cpos : 0≤c := div_nonneg (by linarith) (by positivity)
  have chalf : c≤1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have ceq : c*2=1-1/D := by
    dsimp [c]
    field_simp
  have extra := mul_le_mul_of_nonneg_left (small_square (by positivity) close) cpos
  have half := mul_le_mul_of_nonneg_right chalf positive.le
  change _<1-1/D+ε
  nlinarith only [rate,extra,half,ceq,positive]

theorem green_iff_direction_menus : (type_of% @Green33.green_33) ↔
    ∀ ε : ℝ, 0<ε → ∃ᶠ q : ℕ+ in atTop, ∃ A : Finset (ZMod q), A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε ∧
      ∀ (r : ℕ) (C : Fin r → Type) [∀ i,DecidableEq (C i)] (u : Fin r → (ZMod q)ˣ)
        (f : (i : Fin r) → ZMod q → C i),
        ((unitOutputs A u f).card:ℝ)/q < 1-1/(menuBudget r:ℝ)+ε := by
  constructor
  · intro green ε ep
    let η := min ε (min 1 (ε/4))
    have basis := green η (by dsimp [η]; positivity)
    apply basis.mono
    rintro q ⟨A,full,near⟩
    exact ⟨A,full,near.trans_le (min_le_left ..),fun _ _ _ u f =>
      critical_menu_density q A u f ep (near.trans_le (min_le_right ..))⟩
  · intro h ε ep
    apply (h ε ep).mono
    rintro q ⟨A,full,near,_⟩
    exact ⟨A,full,near⟩

#print axioms critical_menu_density
#print axioms green_iff_direction_menus
end Green33IntervalMenus
