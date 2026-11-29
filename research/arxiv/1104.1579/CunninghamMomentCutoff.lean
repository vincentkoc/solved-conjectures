import CunninghamPrivateMassUpper
import CunninghamPrivateFactorSites

/-! A fixed root cutoff for each moment order keeps all CRT moduli
within the level of distribution, while losing only bounded mass. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Real PrivateFactors
noncomputable section

def rootCut (h x : ℕ) := ⌊(x:ℝ)^(1/(h:ℝ))⌋₊

theorem rootCut_top {h : ℕ} (hp : 0<h) : Tendsto (rootCut h) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity : (0:ℝ)<1/(h:ℝ))).comp tendsto_natCast_atTop_atTop)

theorem rootCut_size {h : ℕ} (hp : 0<h) : ∀ᶠ x : ℕ in atTop,
    1<rootCut h x ∧ rootCut h x≤x ∧ x+1≤rootCut h x^(2*h+1) := by
  filter_upwards [(rootCut_top hp).eventually_ge_atTop 2,eventually_ge_atTop 2] with x hy hx
  have hr : 0<(h:ℝ) := by exact_mod_cast hp
  have fl := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg x : (0:ℝ)≤x) (1/(h:ℝ)))
  have le : rootCut h x≤x := by exact_mod_cast fl.trans (rpow_le_self_of_one_le
    (by exact_mod_cast (by omega : 1≤x)) ((div_le_one hr).mpr (by exact_mod_cast hp)))
  have floor := Nat.lt_floor_add_one ((x:ℝ)^(1/(h:ℝ)))
  change _ < ((rootCut h x:ℕ):ℝ)+1 at floor
  have power : ((x:ℝ)^(1/(h:ℝ)))^h=(x:ℝ) := by rw [←rpow_mul_natCast (by positivity),one_div_mul_cancel hr.ne',rpow_one]
  have bound : x ≤ (rootCut h x+1)^h := by
    have a := pow_le_pow_left₀ (rpow_nonneg (by positivity) _) floor.le h
    rw [power] at a
    exact_mod_cast a
  have size : x≤rootCut h x^(2*h) := by
    apply bound.trans
    rw [pow_mul]
    apply Nat.pow_le_pow_left _ _
    nlinarith [Nat.sub_add_cancel hy]
  refine ⟨hy,le,?_⟩
  rw [pow_succ]
  have pos : 0<rootCut h x^(2*h) := by positivity
  nlinarith [Nat.mul_le_mul_left (rootCut h x^(2*h)) hy]

theorem within_level (k : ℕ) {x : ℕ} (xp : 1≤x) :
    (rootCut (4*(k+1)) x)^k ≤ ⌊(x:ℝ)^(1/4:ℝ)⌋₊ := by
  apply Nat.le_floor
  push_cast
  have fl := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg x : (0:ℝ)≤x) (1/((4*(k+1):ℕ):ℝ)))
  calc
    _ ≤ ((x:ℝ)^(1/((4*(k+1):ℕ):ℝ)))^k := pow_le_pow_left₀ (by positivity) fl _
    _ = _ := (rpow_mul_natCast (by positivity) _ _).symm
    _ ≤ _ := by
      apply rpow_le_rpow_of_exponent_le (by exact_mod_cast xp)
      push_cast
      rw [div_mul_eq_mul_div,one_mul]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith

theorem root_mass (H : ℕ) {h : ℕ} (hp : 0<h) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ x : ℕ in atTop, |mass (moduli H (rootCut h x))-loglogN x|≤K := by
  let a : ℝ := 1/(h:ℝ)
  have ap : 0<a := by dsimp [a];positivity
  let U := log (2*exp 4)+1
  refine ⟨|U|+|log a|+2*H+1,by positivity,?_⟩
  filter_upwards [(rootCut_top hp).eventually mass_lower,(rootCut_top hp).eventually mass_upper,
    rootCut_size hp,eventually_ge_atTop 2] with x low high size hx
  let y := rootCut h x
  have xp : 1<(x:ℝ) := by exact_mod_cast (show 1<x by omega)
  have yp : 1<(y:ℝ) := by exact_mod_cast size.1
  have logle := log_le_log (log_pos yp) (log_le_log (by linarith : 0<(y:ℝ)) (by exact_mod_cast size.2.1 : (y:ℝ)≤x))
  have l := log_le_log (rpow_pos_of_pos (by linarith : (0:ℝ)<x) a) (Nat.lt_floor_add_one ((x:ℝ)^a)).le
  rw [log_rpow (by linarith : (0:ℝ)<x)] at l
  have ll := log_le_log (mul_pos ap (log_pos xp)) l
  rw [log_mul ap.ne' (log_pos xp).ne'] at ll
  change log a+log (log x) ≤ log (log ((y:ℝ)+1)) at ll
  have sub : mass (moduli H y) ≤ mass y.primesLE := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  have w := window_mass H y
  rw [add_assoc] at high
  change mass y.primesLE ≤ log (log y)+U at high
  change log (log ((y:ℝ)+1)) ≤ mass y.primesLE at low
  change |mass (moduli H y)-log (log x)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self U,neg_abs_le (log a),abs_nonneg U,abs_nonneg (log a)]

#print axioms rootCut_size
#print axioms within_level
#print axioms root_mass
end
end CunninghamChain.OrbitMoments
