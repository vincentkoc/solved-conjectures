import Mathlib

/-! A harmonic-square bound for the mean number of divisors of a square. -/

set_option pp.fullNames true

open Finset
open scoped BigOperators

namespace DescartesNumber.SpoofDensity

theorem square_divisor_parameters {d v : ℕ} (vp : 0 < v) (dv : d ∣ v^2) :
    ∃ t k h : ℕ, v=t*k*h ∧ d=t^2*k := by
  have dp := Nat.pos_of_dvd_of_pos dv (pow_pos vp 2)
  obtain ⟨g,t,h,gp,co,hd,hv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left v dp)
  have raw : g*t ∣ g*(g*h^2) := by
    convert dv using 1 <;> first | rw [hd]; ring | rw [hv]; ring
  have tg := (co.pow_right 2).dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left gp).mp raw)
  obtain ⟨k,hk⟩ := tg
  exact ⟨t,k,h,by rw [hv,hk]; ring,by rw [hd,hk]; ring⟩

private def codes (B : ℕ) :=
  (Icc 1 B ×ˢ Icc 1 B).sigma fun z : ℕ × ℕ => Icc 1 (B/(z.1*z.2))

private def decode (z : (Σ _ : ℕ × ℕ, ℕ)) : (Σ _ : ℕ, ℕ) :=
  ⟨z.1.1*z.1.2*z.2,z.1.1^2*z.1.2⟩

theorem square_divisor_budget (B : ℕ) :
    (∑ v ∈ Icc 1 B, ((v^2).divisors.card : ℝ)) ≤ B*(1+Real.log B)^2 := by
  classical
  have sub : ((Icc 1 B).sigma fun v => (v^2).divisors) ⊆ (codes B).image decode := by
    rintro ⟨v,d⟩ hz
    obtain ⟨hv,hd⟩ := mem_sigma.mp hz
    obtain ⟨vp,vb⟩ := mem_Icc.mp hv
    obtain ⟨t,k,h,rfl,rfl⟩ := square_divisor_parameters vp (Nat.mem_divisors.mp hd).1
    have tp : 0<t := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at vp
    have kp : 0<k := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at vp
    have hp : 0<h := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at vp
    refine mem_image.mpr ⟨⟨(t,k),h⟩,mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩,rfl⟩
    · exact mem_Icc.mpr ⟨tp,((Nat.le_mul_of_pos_right t kp).trans (Nat.le_mul_of_pos_right (t*k) hp)).trans vb⟩
    · exact mem_Icc.mpr ⟨kp,le_trans (le_trans (Nat.le_mul_of_pos_left k tp)
        (Nat.le_mul_of_pos_right (t*k) hp)) vb⟩
    · exact mem_Icc.mpr ⟨hp,(Nat.le_div_iff_mul_le (mul_pos tp kp)).mpr (by simpa [mul_comm h] using vb)⟩
  have count := (card_le_card sub).trans (card_image_le)
  simp only [codes,card_sigma,Nat.card_Icc,Nat.add_sub_cancel] at count
  have harm : (∑ i ∈ Icc 1 B, (i:ℝ)⁻¹) ≤ 1+Real.log B := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log B
  have nn : 0 ≤ ∑ i ∈ Icc 1 B, (i:ℝ)⁻¹ := by positivity
  calc
    _ ≤ ∑ z ∈ Icc 1 B ×ˢ Icc 1 B, ((B/(z.1*z.2) : ℕ):ℝ) := by exact_mod_cast count
    _ ≤ ∑ z ∈ Icc 1 B ×ˢ Icc 1 B, B*((z.1:ℝ)⁻¹*(z.2:ℝ)⁻¹) := by
      apply sum_le_sum; intro z _
      simpa [div_eq_mul_inv,Nat.cast_mul,mul_comm, mul_left_comm, mul_assoc] using
        (Nat.cast_div_le (α:=ℝ) (m:=B) (n:=z.1*z.2))
    _ = (B:ℝ)*(∑ i ∈ Icc 1 B, (i:ℝ)⁻¹)^2 := by
      rw [← Finset.mul_sum,Finset.sum_product,pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn harm 2) (Nat.cast_nonneg B)

#print axioms DescartesNumber.SpoofDensity.square_divisor_parameters
#print axioms DescartesNumber.SpoofDensity.square_divisor_budget
end DescartesNumber.SpoofDensity
