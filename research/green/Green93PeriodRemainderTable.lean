import Green93PeriodFourierGram

/-! Evaluation of integer remainder coordinates at roots of a monic divisor. -/

open Finset Matrix Polynomial Complex
open scoped BigOperators ComplexConjugate Matrix
open Green93PeriodFourierGram

namespace Green93PeriodRemainderTable

noncomputable def table (f : ℤ[X]) (m : ℕ) : Matrix (Fin f.natDegree) (Fin m) ℤ :=
  .of fun i j => ((X ^ j.val : ℤ[X]) %ₘ f).coeff i.val

theorem evaluated (f : ℤ[X]) (hf : f.Monic) (hn : f ≠ 1) (m : ℕ)
    (z : Fin f.natDegree → ℂ) (hz : ∀ i, f.eval₂ (Int.castRingHom ℂ) (z i) = 0) :
    vandermonde z * (table f m).map (Int.castRingHom ℂ) = powerTable m z := by
  ext i j
  simp only [Matrix.mul_apply, vandermonde_apply, Matrix.map_apply, table, Matrix.of_apply,
    powerTable]
  rw [Fin.sum_univ_eq_sum_range (fun t => z i ^ t * (Int.castRingHom ℂ) (((X^j.val : ℤ[X]) %ₘ f).coeff t))]
  have h := eval₂_eq_sum_range' (Int.castRingHom ℂ) (natDegree_modByMonic_lt (X^j.val) hf hn) (z i)
  rw [eval₂_modByMonic_eq_self_of_root (hz i)] at h
  simpa [mul_comm] using h.symm

theorem inverse_conj {m : ℕ} (hm : 0 < m) {z : ℂ} (h : z^m=1) : z⁻¹ = conj z := by
  symm
  apply eq_inv_of_mul_eq_one_left
  simpa [norm_eq_one_of_pow_eq_one h hm.ne'] using Complex.conj_mul' z

theorem norm_determinant (f : ℤ[X]) (hf : f.Monic) (hn : f ≠ 1) {m : ℕ} (hm : 0 < m)
    (z : Fin f.natDegree → ℂ) (hi : Function.Injective z) (hp : ∀ i, (z i)^m=1)
    (hz : ∀ i, f.eval₂ (Int.castRingHom ℂ) (z i) = 0) :
    ‖(vandermonde z).det‖^2 * ‖(((table f m)*(table f m)ᵀ).det : ℂ)‖ = (m:ℝ)^f.natDegree := by
  let φ := Int.castRingHom ℂ
  let R := (table f m).map φ
  have hc : ∀ i, f.eval₂ φ (z i)⁻¹ = 0 := by
    intro i
    rw [inverse_conj hm (hp i)]
    have e := congrArg (starRingEnd ℂ) (hz i)
    simpa [Polynomial.eval₂_at_apply, φ] using e
  have h := determinant hm hi hp R (evaluated f hf hn m z hz) (evaluated f hf hn m _ hc)
  have hV : vandermonde (fun i => (z i)⁻¹) = (vandermonde z).map (starRingEnd ℂ) := by
    ext i j
    simp [vandermonde_apply, inverse_conj hm (hp i)]
  have hR : (R*Rᵀ).det = φ (((table f m)*(table f m)ᵀ).det) := by
    rw [RingHom.map_det]
    change _ = (((table f m)*(table f m)ᵀ).map φ).det
    rw [Matrix.map_mul]
    rfl
  have hcV : ((vandermonde z).map (starRingEnd ℂ)).det = (starRingEnd ℂ) (vandermonde z).det :=
    ((starRingEnd ℂ).map_det _).symm
  rw [hV, hcV, hR] at h
  have H := congrArg norm h
  simpa [φ, norm_mul, norm_pow, sq, mul_right_comm, mul_comm, mul_assoc] using H

end Green93PeriodRemainderTable
