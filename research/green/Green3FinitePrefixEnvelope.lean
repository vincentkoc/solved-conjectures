import Green3FiniteMeshBounds
import Green3ProductFreePrefixInput

/-! # Sharp finite-mesh bound from the Franchi–Gowers–Yip prefix theorem -/

namespace Green3FinitePrefixEnvelope

open Finset

noncomputable def profile (k : ℕ) (d : ℝ) : ℝ := d*(1-d^(3*k))/(1+d+d^2)

theorem mesh_bound {T : Finset ℕ} {a k : ℕ} (ha : a∈T) (low : ∀ i∈T,a ≤ i)
    (sep : ∀ i∈T,∀ j∈T,∀ l∈T,l+1 < i+j ∨ i+j+2<l) (size : T.card≤k*a)
    {q : ℝ} (hq : 0<q) (one : q<1) :
    (1-q)*(∑ j∈T,q^j) ≤ profile k (q^a) := by
  obtain ⟨f,inj,fit⟩ := Green3ProductFreePrefixInput.matching T a ha low sep
  have bound := Green3FiniteMeshBounds.shifted T a low f inj fit hq one
  have s : 0<q^a := pow_pos hq _
  have trim : (q^a)^(3*k) ≤ q^(3*T.card) := by
    rw [←pow_mul]
    apply pow_le_pow_of_le_one hq.le one.le
    nlinarith
  unfold profile
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (q^a)*((q^a+1+(q^a)⁻¹)*((1-q)*∑ j∈T,q^j)) := by field_simp; ring
    _ ≤ (q^a)*(1-q^(3*T.card)) := mul_le_mul_of_nonneg_left bound s.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) s.le

theorem continuous_profile (k : ℕ) : Continuous (profile k) := by
  unfold profile
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  nlinarith [sq_nonneg (x+1/2)]

theorem nonneg {k : ℕ} {d : ℝ} (h : 0≤d) (one : d≤1) : 0 ≤ profile k d := by
  unfold profile
  exact div_nonneg (mul_nonneg h (sub_nonneg.mpr (pow_le_one₀ h one))) (by positivity)

end Green3FinitePrefixEnvelope

#print axioms Green3FinitePrefixEnvelope.mesh_bound
