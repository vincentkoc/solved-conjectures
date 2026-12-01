import Green93DivisorCoefficient
import Green93ConditionedCoefficientModel

/-! Simultaneous factor events and normalized limits on the fixed-endpoint sample. -/

open Polynomial Filter Asymptotics Finset
open scoped Topology
open Green93DivisorCoefficient Green93ConditionedCoefficientModel

namespace Green93FactorPairAsymptotics

theorem period_of_geom {f : ℤ[X]} {m : ℕ} (h : f ∣ ∑ i ∈ range m, X^i) :
    f ∣ X^m-1 := by
  rw [← geom_sum_mul X m]
  exact h.trans (dvd_mul_right _ _)

theorem joint_iff {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    {m : ℕ} (hm : 0 < m) (hp : f*g ∣ X^m-1) (p : ℤ[X]) :
    f ∣ p ∧ g ∣ p ↔ f*g ∣ p := by
  let φ := Int.castRingHom ℂ
  have hsep : (X^m-1 : ℂ[X]).Separable := by
    simpa using separable_X_pow_sub_C 1 (by exact_mod_cast hm.ne' : (m:ℂ)≠0) one_ne_zero
  have hmapped : f.map φ * g.map φ ∣ (X^m-1 : ℂ[X]) := by
    simpa using (map_dvd (mapRingHom φ) hp)
  have hr := IsRelPrime.of_squarefree_mul (hsep.squarefree.squarefree_of_dvd hmapped)
  constructor
  · rintro ⟨ha,hb⟩
    apply (map_dvd_map φ Int.cast_injective (hf.mul hg)).mp
    rw [Polynomial.map_mul]
    exact hr.mul_dvd (map_dvd (mapRingHom φ) ha) (map_dvd (mapRingHom φ) hb)
  · intro h
    exact ⟨(dvd_mul_right f g).trans h, (dvd_mul_left g f).trans h⟩

theorem normalized_limit {p : ℕ → ℝ} {a c : ℝ}
    (h : (fun n : ℕ => p n - c * (n:ℝ)^a) =O[atTop] (fun n : ℕ => (n:ℝ)^(a-1))) :
    Tendsto (fun n : ℕ => p n / (n:ℝ)^a) atTop (𝓝 c) := by
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast (by omega : 0 < n)
  have ho : (fun n : ℕ => (n:ℝ)^(a-1)) =o[atTop] (fun n : ℕ => (n:ℝ)^a) := by
    apply (isLittleO_iff_tendsto' (hn.mono fun n h e => ((Real.rpow_pos_of_pos h a).ne' e).elim)).mpr
    apply (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr'
    filter_upwards [hn] with n h
    change (n:ℝ)⁻¹ = (n:ℝ)^(a-1) / (n:ℝ)^a
    rw [← Real.rpow_sub h, sub_right_comm, sub_self, zero_sub, Real.rpow_neg_one]
  have H := (h.trans_isLittleO ho).tendsto_div_nhds_zero
  have H' := H.add (tendsto_const_nhds (x := c))
  rw [zero_add] at H'
  apply H'.congr'
  filter_upwards [hn] with n h
  change (p n - c*(n:ℝ)^a)/(n:ℝ)^a + c = p n/(n:ℝ)^a
  field_simp [(Real.rpow_pos_of_pos h a).ne']
  ring

noncomputable def marginal (f : ℤ[X]) (n : ℕ) : ℝ := probability n (fun p => f ∣ p)

noncomputable def correlation (f g : ℤ[X]) (n : ℕ) : ℝ :=
  probability n (fun p => f ∣ p ∧ g ∣ p) / (marginal f n * marginal g n)

noncomputable def exponent (f : ℤ[X]) : ℝ := -(f.natDegree : ℝ) / 2

def leadingTerm (f : ℤ[X]) : Prop :=
  (fun n : ℕ => marginal f n - coefficient f * (n:ℝ)^(exponent f)) =O[atTop]
    (fun n : ℕ => (n:ℝ)^(exponent f-1))

theorem correlation_limit {f g : ℤ[X]} (hf : f.Monic) (hg : g.Monic)
    (hd : 0 < f.natDegree) (he : 0 < g.natDegree) {m : ℕ} (hm : 0 < m)
    (hp : f*g ∣ X^m-1) (Hf : leadingTerm f) (Hg : leadingTerm g) (Hp : leadingTerm (f*g)) :
    Tendsto (correlation f g) atTop (𝓝 |(f.resultant g : ℝ)|) := by
  have hcf := positive hf hd hm ((dvd_mul_right f g).trans hp)
  have hcg := positive hg he hm ((dvd_mul_left g f).trans hp)
  have H := (normalized_limit Hp).div ((normalized_limit Hf).mul (normalized_limit Hg))
    (mul_ne_zero hcf.ne' hcg.ne')
  have hvalue : coefficient (f*g)/(coefficient f * coefficient g) = |(f.resultant g : ℝ)| := by
    rw [product hf hg hd he]
    field_simp
  rw [hvalue] at H
  have hpow : exponent (f*g) = exponent f + exponent g := by
    simp only [exponent, natDegree_mul hf.ne_zero hg.ne_zero, Nat.cast_add]
    ring
  have hE : (fun p => f ∣ p ∧ g ∣ p) = (fun p => f*g ∣ p) :=
    funext fun p => propext (joint_iff hf hg hm hp p)
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  change marginal (f*g) n / (n:ℝ)^(exponent (f*g)) /
    (marginal f n/(n:ℝ)^(exponent f) * (marginal g n/(n:ℝ)^(exponent g))) = correlation f g n
  rw [correlation, hE, div_mul_div_comm, ← Real.rpow_add hn', ← hpow,
    div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hn' _).ne']
  rfl

end Green93FactorPairAsymptotics
