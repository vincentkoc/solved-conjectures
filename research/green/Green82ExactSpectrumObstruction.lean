import Green82PrescribedOrderNecessity

/-! # Every two-frequency sum has a dyadic rational zero -/

open Green82RationalCosine Green82PrescribedOrderNecessity

namespace Green82ExactSpectrumObstruction

theorem pair_zero {a b : ℤ} (h : b<a) : ∃ k : ℕ,
    cosineSum {a,b} ((2:ℝ)^(k+1))⁻¹ = 0 := by
  have hv : ((a-b).toNat:ℤ)=a-b := Int.toNat_of_nonneg (by omega)
  obtain ⟨k,m,⟨u,hu⟩,hm⟩ := Nat.exists_eq_two_pow_mul_odd (show (a-b).toNat≠0 by omega)
  have hab : (a:ℝ)-b = (2:ℝ)^k*(2*(u:ℝ)+1) := by
    rw [hm,hu] at hv
    exact_mod_cast hv.symm
  refine ⟨k,?_⟩
  rw [cosineSum,Finset.sum_insert (by simpa using h.ne'),Finset.sum_singleton,Real.cos_add_cos]
  suffices hcos : Real.cos ((2*Real.pi*a*((2:ℝ)^(k+1))⁻¹ -
      2*Real.pi*b*((2:ℝ)^(k+1))⁻¹)/2) = 0 by rw [hcos,mul_zero]
  apply Real.cos_eq_zero_iff.2
  refine ⟨u,?_⟩
  push_cast
  rw [show (2*Real.pi*a*((2:ℝ)^(k+1))⁻¹ - 2*Real.pi*b*((2:ℝ)^(k+1))⁻¹)/2 =
    Real.pi*((a:ℝ)-b)/((2:ℝ)^(k+1)) by ring,hab,pow_succ]
  field_simp

theorem two_frequencies {A : Finset ℤ} (hA : A.card=2) :
    ∃ k : ℕ, Hits A {2^(k+1)} := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.1 hA
  have hx : ∃ k : ℕ, cosineSum {a,b} ((2:ℝ)^(k+1))⁻¹=0 := by
    rcases lt_or_gt_of_ne hab with hl|hr
    · simpa [Finset.pair_comm] using pair_zero hl
    · exact pair_zero hr
  obtain ⟨k,hk⟩ := hx
  refine ⟨k,?_⟩
  intro q hq
  have eq := Finset.mem_singleton.1 hq
  subst q
  have hp : 1<2^(k+1) := Nat.one_lt_pow (by omega) (by decide)
  refine ⟨((2^(k+1):ℕ):ℚ)⁻¹,⟨by positivity,inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)⟩,
    Rat.inv_natCast_den_of_pos (by omega),?_⟩
  simpa using hk

#print axioms two_frequencies
end Green82ExactSpectrumObstruction
