import CunninghamPrimeDirichletMass

/-! A fixed reduced class contributes only O(1/φ(m)) reciprocal mass
on (k,k²]. The Dirichlet-series approach needs no uniform PNT in progressions. -/
namespace CunninghamChain.SeriesDeficit
open Filter Finset Real Topology PrimeMass
open scoped Classical
noncomputable section

private theorem prime_band_weight {k p : ℕ} (hk : 2≤k) (hp : p.Prime) (lo : k<p) (hi : p≤k^2) :
    log k*(p:ℝ)⁻¹ ≤ exp 2*(log p/(p:ℝ)^(1+(log k)⁻¹)) := by
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have lk := log_pos (by exact_mod_cast (show 1<k by omega) : (1:ℝ)<k)
  have l1 := log_le_log kp (Nat.cast_le.mpr lo.le)
  have l2 := log_le_log pp (by exact_mod_cast hi : (p:ℝ)≤(k:ℝ)^2)
  rw [log_pow] at l2
  have bd : log p/log k≤2 := (div_le_iff₀ lk).mpr (by simpa using l2)
  rw [rpow_add pp,rpow_one,rpow_def_of_pos pp,←div_eq_mul_inv,←mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = log k*exp (log p/log k) := by field_simp
    _ ≤ log p*exp 2 := mul_le_mul l1 (exp_le_exp.mpr bd) (exp_pos _).le (lk.le.trans l1)
    _ = _ := mul_comm _ _

theorem progression_band_mass (m : ℕ) (mp : 0 < m) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
      (∀ p∈Q, p.Prime ∧ k<p ∧ p≤k^2 ∧ (p:ZMod m)=1) →
      (∑ p∈Q,(p:ℝ)⁻¹) ≤ 2*exp 2*(m.totient:ℝ)⁻¹ := by
  let : NeZero m := ⟨mp.ne'⟩
  let s := fun k : ℕ => 1+(log k)⁻¹
  have ll := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have tends : Tendsto s atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [s,Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_zero.comp ll)
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
      exact lt_add_of_pos_right _ (inv_pos.mpr (log_pos (by exact_mod_cast (show 1<k by omega))))
  let A : Set ℕ := {n | (n:ZMod m)=1}
  have mt : 0<(m.totient:ℝ)⁻¹ := by exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr mp))
  have lim := (mass_progression (1:ZMod m) isUnit_one).comp tends
  filter_upwards [lim.eventually_lt_const (show (m.totient:ℝ)⁻¹<2*(m.totient:ℝ)⁻¹ by linarith),
    eventually_ge_atTop (2:ℕ)] with k small hk
  intro Q good
  have lk := log_pos (by exact_mod_cast (show 1<k by omega) : (1:ℝ)<k)
  have sp : 1<s k := lt_add_of_pos_right _ (inv_pos.mpr lk)
  have point (p : ℕ) (hp : p∈Q) : log k*(p:ℝ)⁻¹ ≤ exp 2*(weight A p/(p:ℝ)^(s k)) := by
    obtain ⟨pr,lo,hi,one⟩ := good p hp
    simpa only [weight,if_pos (show p.Prime ∧ p∈A from ⟨pr,one⟩),s] using prime_band_weight hk pr lo hi
  have agg := sum_le_sum point
  simp only [←mul_sum] at agg
  have bound : (∑ p∈Q,weight A p/(p:ℝ)^(s k)) ≤ mass A (s k) :=
    (summable_weight A sp).sum_le_tsum Q (fun n _ => div_nonneg (weight_nonneg ..) (by positivity))
  have obs := agg.trans (mul_le_mul_of_nonneg_left bound (exp_pos _).le)
  change (s k-1)*mass A (s k)<2*(m.totient:ℝ)⁻¹ at small
  rw [show s k-1=(log k)⁻¹ by dsimp [s];ring] at small
  have res := mul_le_mul_of_nonneg_left obs (inv_pos.mpr lk).le
  calc
    _ = (log k)⁻¹ * (log k*(∑ p∈Q,(p:ℝ)⁻¹)) := by field_simp
    _ ≤ _ := res
    _ = exp 2*((log k)⁻¹*mass A (s k)) := by ring
    _ ≤ _ := by simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left small.le (exp_pos 2).le

#print axioms progression_band_mass
end
end CunninghamChain.SeriesDeficit
