import ThetaWeightedConductorCriterion

/-! The exact power-weight threshold of the original primitive theta coefficients. -/
namespace Arxiv.«2501.03234».ThetaConductorPowerThreshold
open Finset Real ThetaWeightedConductorCriterion ThetaSpectralVariance
noncomputable section

private theorem single {q : ℕ} (ho : Odd q) (hq : 1<q) (s : ℝ) :
    (q:ℝ)^s*weight q=(q:ℝ)^(s-2) := by
  have h : 0 < (q:ℝ) := Nat.cast_pos.mpr ho.pos
  rw [weight,if_pos ⟨ho,hq⟩,rpow_sub h,rpow_two,div_eq_mul_inv]

theorem original (s : ℝ) :
    Summable (fun u : Mode => (u.modulus:ℝ)^s*u.mass) ↔ s<1 := by
  rw [ThetaWeightedConductorCriterion.original (a:=fun q => (q:ℝ)^s) (fun q => rpow_nonneg (Nat.cast_nonneg _) _)]
  constructor
  · intro h
    by_contra! h₁
    let v := fun n : ℕ => 2*n+3
    have inj : Function.Injective v := by intro n m he;dsimp [v] at he;omega
    have G := (h.comp_injective inj).mul_left 3
    have H : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)⁻¹) := by
      apply Summable.of_nonneg_of_le (fun _ => by positivity) _ G
      intro n
      have ho : Odd (v n) := ⟨n+1,by dsimp [v];omega⟩
      have hq : 1<v n := by dsimp [v];omega
      have hq' := Nat.one_lt_cast (α:=ℝ).mpr hq
      have e : (v n:ℝ)⁻¹ ≤ (v n:ℝ)^(s-2) := by
        rw [←rpow_neg_one]
        exact rpow_le_rpow_of_exponent_le hq'.le (by linarith)
      change _ ≤ 3*((v n:ℝ)^s*weight (v n))
      rw [single ho hq]
      apply le_trans _ (mul_le_mul_of_nonneg_left e (by norm_num))
      rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity : 0 < (v n:ℝ))]
      dsimp [v];push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) n]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp H)
  · intro hs
    have H := Real.summable_nat_rpow.mpr (show s-2 < -1 by linarith)
    apply Summable.of_nonneg_of_le _ _ H
    · intro q
      unfold weight
      split <;> positivity
    · intro q
      by_cases hp : Odd q ∧ 1<q
      · exact (single hp.1 hp.2 s).le
      · simp [weight,hp,rpow_nonneg (Nat.cast_nonneg q)]

#print axioms original
end
end Arxiv.«2501.03234».ThetaConductorPowerThreshold
