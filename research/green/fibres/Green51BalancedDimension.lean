import Green51DerivativeParity

/-! # Nyberg’s dimension bound for balanced derivatives -/

namespace Green51FibreBalance
open Finset
open scoped Classical
variable {W G : Type*} [AddCommGroup W] [AddCommGroup G] [Module F W] [Module F G] [Fintype W] [Fintype G] [DecidableEq G]
theorem dimension_bound [Fintype (Module.Dual F G)] (m : ℕ) (hm : 0 < m)
    (dc : Fintype.card (Module.Dual F G) = 2^m) (multiple : 2^m ∣ Fintype.card W)
    (f : W → G) (k : ℕ) (balanced : ∀ h : W, h ≠ 0 → ∀ v : G, (univ.filter fun x => f x+f (x+h) = v).card = k) :
    2^(2*m) ≤ Fintype.card W := by
  classical
  let D := Module.Dual F G
  let w (l : D) : ℤ := ∑ x, sign (l (f x))
  have two : Even (Fintype.card D) := by
    rw [dc]; exact Even.pow_of_ne_zero even_two (by omega)
  have many : 1 < Fintype.card D := by rw [dc]; exact one_lt_pow₀ (by decide) (by omega)
  haveI : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨l0, nz⟩ := exists_ne (0 : D)
  let t := w l0
  have tsq : t^2 = Fintype.card W := square f k balanced l0 nz
  obtain ⟨s, odd, expansion⟩ := odd_combination w t two (fun l nl => sq_eq_sq_iff_eq_or_eq_neg.mp ((square f k balanced l nl).trans tsq.symm))
  have divsum : (2 : ℤ)^m ∣ ∑ l, w l := by
    change (2 : ℤ)^m ∣ ∑ l : D, ∑ x : W, sign (l (f x))
    rw [sum_comm]
    apply Finset.dvd_sum
    intro x _
    rw [dual_delta, dc]
    split_ifs <;> simp
  have wzero : w 0 = Fintype.card W := by
    change (∑ x, sign ((0 : G →ₗ[F] F) (f x))) = Fintype.card W
    simp [sign]
  have d0 : (2 : ℤ)^m ∣ w 0 := by rw [wzero]; exact_mod_cast multiple
  rw [expansion] at divsum
  obtain ⟨u, hu⟩ := cancel_odd m odd ((dvd_add_right d0).mp divsum)
  have pos : (0 : ℤ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have un : u ≠ 0 := by rintro rfl; simp [hu] at tsq; omega
  have us : 1 ≤ u^2 := by have hpos := sq_pos_of_ne_zero un; omega
  have cb : (0 : ℤ) ≤ ((2 : ℤ)^m)^2 := sq_nonneg _
  have eq : ((2 : ℤ)^m)^2*u^2 = Fintype.card W := by rw [← mul_pow, ← hu, tsq]
  have le : ((2 : ℤ)^m)^2 ≤ Fintype.card W := by nlinarith [mul_nonneg cb (sub_nonneg.mpr us)]
  rw [← pow_mul] at le
  rw [Nat.mul_comm 2 m]; exact_mod_cast le
end Green51FibreBalance

#print axioms Green51FibreBalance.dimension_bound
