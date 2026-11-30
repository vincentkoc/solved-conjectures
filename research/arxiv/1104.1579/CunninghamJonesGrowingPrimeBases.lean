import CunninghamJonesPrimeBasePowerSaving
import Erdos478IntegralMeanCalibration

/-! With density one among prime bases through X, every positive prime-power
degree is irreducible simultaneously for the odd Jones parameters through X^α. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Filter Real Polynomial
open scoped Topology Classical
noncomputable section

theorem vanishing_exceptions {α : ℝ} (lo : 0 ≤ α) (hi : α < 1/7) :
    Tendsto (fun X : ℕ => ((badBases ⌊(X:ℝ)^α⌋₊ X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  let δ := 1/7-α
  let c := log 2/2
  have dp : 0 < δ := sub_pos.mpr hi
  have cp : 0 < c := by dsimp [c];positivity
  have dec := (isLittleO_log_rpow_atTop dp).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have upper := (dec.const_mul 313).div_const c
  rw [mul_zero,zero_div] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [Erdos478.MaximalWindows.chebyshev_denominator,eventually_ge_atTop 2] with X base two
    have xr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have xp := zero_lt_one.trans xr
    have lp := log_pos xr
    have pos : (0:ℝ) < X.primeCounting := pos_of_mul_pos_left ((mul_pos cp xp).trans_le base) lp.le
    have id : (X:ℝ)^(6/7+α)*(X:ℝ)^δ = X := by
      rw [←rpow_add xp]; dsimp [δ]; convert rpow_one (X:ℝ) using 2; ring
    have cc := growing_parameter_count X (by omega) lo hi.le
    change _ ≤ 313*(log X/(X:ℝ)^δ)/c
    rw [div_le_iff₀ pos]
    have step : c*((X:ℝ)^(6/7+α)*(X:ℝ)^δ) ≤ X.primeCounting*log X := by rwa [id]
    have rp := rpow_pos_of_pos xp δ
    calc
      _ ≤ _ := cc
      _ ≤ _ := by
        field_simp [ne_of_gt cp,ne_of_gt rp]
        rw [show (6+7*α)/7=6/7+α by ring]
        nlinarith only [step]

def good (α : ℝ) (X : ℕ) := X.primesLE.filter fun q => ∀ t : ℕ, 3 ≤ t → Odd t →
  t ≤ ⌊(X:ℝ)^α⌋₊ → ∀ n : ℕ,
    Irreducible ((jonesSumPolynomial (jonesConstant t) (q^n)).map (Int.castRingHom ℚ))

theorem density_one {α : ℝ} (lo : 0 ≤ α) (hi : α < 1/7) :
    Tendsto (fun X : ℕ => ((good α X).card:ℝ)/X.primeCounting) atTop (𝓝 1) := by
  have limit := (tendsto_const_nhds (x:=(1:ℝ))).sub (vanishing_exceptions lo hi)
  rw [sub_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_ge_atTop 2] with X two
  have mem (q : ℕ) : (∀ t : ℕ, 3 ≤ t → Odd t → t ≤ ⌊(X:ℝ)^α⌋₊ → ∀ n : ℕ,
      Irreducible ((jonesSumPolynomial (jonesConstant t) (q^n)).map (Int.castRingHom ℚ))) ↔
      ¬∃ t∈parameters ⌊(X:ℝ)^α⌋₊, ∃ n : ℕ,
      ¬Irreducible ((jonesSumPolynomial (jonesConstant t) (q^n)).map (Int.castRingHom ℚ)) := by
    simp only [parameters,mem_filter,mem_range,Nat.lt_succ_iff,not_exists,not_and,not_not]
    exact ⟨fun h t ht => h t ht.2.1 ht.2.2 ht.1,fun h t h₁ h₂ h₃ => h t ⟨h₃,h₁,h₂⟩⟩
  have total : (good α X).card + (badBases ⌊(X:ℝ)^α⌋₊ X).card = X.primeCounting := by
    unfold good badBases
    simp_rw [mem]
    rw [Nat.add_comm,card_filter_add_card_filter_not,Nat.primesLE_card_eq_primeCounting]
  have nz : (0:ℝ) < X.primeCounting := by
    exact_mod_cast (show 0 < X.primeCounting from (show 0 < (2:ℕ).primeCounting by decide).trans_le (Nat.monotone_primeCounting two))
  have real_total : ((good α X).card:ℝ) + (badBases ⌊(X:ℝ)^α⌋₊ X).card=X.primeCounting := by exact_mod_cast total
  change 1-_/((X.primeCounting:ℝ)) = _/_
  field_simp
  linarith only [real_total]

#print axioms vanishing_exceptions
#print axioms density_one
end
end CunninghamChain.JonesOrderGrid
