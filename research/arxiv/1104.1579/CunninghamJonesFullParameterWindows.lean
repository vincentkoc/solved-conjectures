import CunninghamJonesFifthRootWindows

/-! Ordinary relative density with no omitted parameter or sample size. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Real Filter Polynomial
open scoped Classical Topology
noncomputable section

def allGood (T X : ℕ) := X.primesLE.filter fun q => ∀ t∈parameters T, ∀ n : ℕ,
  Irreducible ((jonesSumPolynomial (jonesConstant t) (q^n)).map (Int.castRingHom ℚ))

theorem full_window_density {T : ℕ → ℕ} (width : Tendsto (fun X : ℕ => (T X:ℝ)/(X:ℝ)^(1/5:ℝ))
    atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((allGood (T X) X).card:ℝ)/X.primeCounting) atTop (𝓝 1) := by
  have limit := (tendsto_const_nhds (x:=(1:ℝ))).sub (fifth_root_windows width)
  rw [sub_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_ge_atTop 2] with X two
  have all : (allGood (T X) X).card + (badBases (T X) X).card = X.primeCounting := by
    unfold allGood badBases
    classical
    have cmp {q : ℕ} : (∀ t∈parameters (T X),∀ n : ℕ,
        Irreducible ((jonesSumPolynomial (jonesConstant t) (q^n)).map (Int.castRingHom ℚ))) ↔
        ¬∃ t∈parameters (T X),∃ n : ℕ,
        ¬Irreducible ((jonesSumPolynomial (jonesConstant t) (q^n)).map (Int.castRingHom ℚ)) := by simp
    simp_rw [cmp]
    rw [Nat.add_comm,card_filter_add_card_filter_not,Nat.primesLE_card_eq_primeCounting]
  have nz : (0:ℝ) < X.primeCounting := by
    exact_mod_cast (show 0 < (2:ℕ).primeCounting by decide).trans_le (Nat.monotone_primeCounting two)
  have sum : ((allGood (T X) X).card:ℝ)+(badBases (T X) X).card=X.primeCounting := by exact_mod_cast all
  change 1-_/((X.primeCounting:ℝ)) = _/_
  field_simp
  linarith only [sum]

theorem full_power_windows {α : ℝ} (lt : α<1/5) :
    Tendsto (fun X : ℕ => ((allGood ⌊(X:ℝ)^α⌋₊ X).card:ℝ)/X.primeCounting) atTop (𝓝 1) := by
  apply full_window_density
  have dec := (tendsto_rpow_neg_atTop (sub_pos.mpr lt)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds dec
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_ge_atTop 1] with X one
    have xp : (0:ℝ)<X := by exact_mod_cast one
    change _ ≤ (X:ℝ)^(-(1/5-α))
    rw [show -(1/5-α)=α-1/5 by ring,rpow_sub xp]
    exact div_le_div_of_nonneg_right (Nat.floor_le (rpow_nonneg xp.le _)) (rpow_nonneg xp.le _)

#print axioms full_window_density
#print axioms full_power_windows
end
end CunninghamChain.JonesOrderGrid
