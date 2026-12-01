import CunninghamJonesQuinticWindowGroups

/-! Relative density among odd parameters of simultaneous full symmetric
Galois groups throughout the effective shift window. -/
namespace CunninghamChain.QuinticBanks
open Finset Filter JonesFactorCounting
open scoped Classical Topology
noncomputable section

theorem moving_full_density : Tendsto
    (fun N : ℕ => (((oddParameters N).filter fullWindow).card:ℝ)/(oddParameters N).card)
    atTop (𝓝 1) := by
  apply complement_density
  have h := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (24:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (8:ℕ)] with N ge
    have nat : N≤4*(oddParameters N).card := by rw [odd_parameter_count];omega
    have op : 0<((oddParameters N).card:ℝ) := by exact_mod_cast (show 0<(oddParameters N).card by omega)
    have tp : 0<(N:ℝ) := by positivity
    have bound : (N:ℝ)≤4*(oddParameters N).card := by exact_mod_cast nat
    have r := Real.sqrt_nonneg (N:ℝ)
    have square := Real.sq_sqrt tp.le
    have one : (1:ℝ)≤Real.sqrt N := (Real.one_le_sqrt).mpr (by exact_mod_cast (show 1≤N by omega))
    have sr : (((3*N).sqrt:ℝ))^2≤3*(N:ℝ) := by
      have x := Nat.sqrt_le (3*N)
      exact_mod_cast (show (3*N).sqrt^2≤3*N by simpa [sq] using x)
    have root : (((3*N).sqrt:ℝ))≤2*Real.sqrt N := by
      apply (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp
      nlinarith only [sr,square,tp]
    have cnt : (((oddParameters N).filter (fun t => ¬fullWindow t)).card:ℝ)≤2*((3*N).sqrt+1:ℝ) := by
      exact_mod_cast moving_exception_count N
    have small : (((oddParameters N).filter (fun t => ¬fullWindow t)).card:ℝ)≤6*Real.sqrt N := by
      linarith only [cnt,root,one]
    apply (div_le_div_iff₀ op (Real.sqrt_pos.mpr tp)).mpr
    calc
      _ ≤ (6*Real.sqrt N)*Real.sqrt N := mul_le_mul_of_nonneg_right small r
      _ = 6*N := by rw [mul_assoc,←sq,square]
      _ ≤ _ := by linarith only [bound]

#print axioms moving_full_density
end
end CunninghamChain.QuinticBanks
