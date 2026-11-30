import CunninghamJonesDyadicCoefficientLifts

/-! Each integral dyadic coefficient of a reduced polynomial is detected by the root values. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial Classical
noncomputable section

theorem dyadic_content_of_values {a j : ℕ} (jp : 0<j) {A : DyadicPolynomial} (s : ℕ)
    (deg : A.degree<(jonesSumPolynomial (4*a+2) j).degree)
    (bound : ∀ z∈((jonesSumPolynomial (4*a+2) j).map (Int.castRingHom Dyadic)).roots,
      ‖dyadicEval z A‖≤radius s) : C ((2:ℤ_[2])^s)∣A := by
  obtain ⟨W,wd,diff⟩ := integral_coefficient_lift A s
  have wb : rootBound (jonesSumPolynomial (4*a+2) j) W s := by
    intro z hz
    have zp : ‖z‖≤1 := finite_root_norm_le jp (m:=4*a+2) (isRoot_of_mem_roots (by rwa [finite_map_int]))
    have delta := dyadic_scalar_bound zp diff
    rw [map_sub,dyadicEval_int] at delta
    have triangle := (IsUltrametricDist.norm_add_le_max (atRoot z W-dyadicEval z A) (dyadicEval z A)).trans
      (max_le delta (bound z hz))
    simpa using triangle
  obtain ⟨V,eq⟩ := content_of_reduced_root_bound jp s (wd.trans_lt deg) wb
  have vw : C ((2:ℤ_[2])^s)∣W.map (Int.castRingHom ℤ_[2]) := by
    refine ⟨V.map (Int.castRingHom ℤ_[2]),?_⟩
    rw [eq,Polynomial.map_mul,Polynomial.map_C,map_pow,map_ofNat]
  simpa using dvd_sub vw diff

theorem integer_norm_threshold (b : ℤ_[2]) (s : ℕ) :
    ‖b‖≤radius s ↔ (2:ℤ_[2])^s∣b := by
  have h := PadicInt.norm_le_pow_iff_mem_span_pow b s
  rw [Ideal.mem_span_singleton] at h
  simpa [radius,zpow_neg,one_div] using h

#print axioms dyadic_content_of_values
#print axioms integer_norm_threshold
end
end CunninghamChain.JonesFactorCounting
