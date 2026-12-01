import Mathlib

/-! Absolute discriminants as squared Vandermonde determinants on enumerated complex roots. -/

open Finset Polynomial Matrix
open scoped BigOperators

namespace Green93RootDifferenceDiscriminant

noncomputable def rootPoly {d : ℕ} (z : Fin d → ℂ) : ℂ[X] := ∏ i, (X - C (z i))

theorem monic {d : ℕ} (z : Fin d → ℂ) : (rootPoly z).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))

theorem degree_eq {d : ℕ} (z : Fin d → ℂ) : (rootPoly z).natDegree = d := by
  classical
  simp [rootPoly, natDegree_prod _ _ fun i _ => X_sub_C_ne_zero (z i)]

theorem roots_eq {d : ℕ} (z : Fin d → ℂ) :
    (rootPoly z).roots = Finset.univ.val.map z := by
  classical
  simpa only [rootPoly, Finset.prod, Multiset.map_map, Function.comp_def] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map z)

theorem derivative_at {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    (rootPoly z).derivative.eval (z i) = ∏ j ∈ univ.erase i, (z i - z j) := by
  classical
  rw [rootPoly, ← mul_prod_erase _ _ (mem_univ i), derivative_mul]
  simp [eval_prod]

theorem off_diagonal {d : ℕ} (z : Fin d → ℂ) :
    (∏ i, ∏ j ∈ univ.erase i, ‖z i-z j‖) = ‖(vandermonde z).det‖^2 := by
  classical
  have hpart (i : Fin d) : univ.erase i = Iio i ∪ Ioi i := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have hrow (i : Fin d) : (∏ j ∈ univ.erase i, ‖z i-z j‖) =
      (∏ j ∈ Iio i, ‖z i-z j‖) * ∏ j ∈ Ioi i, ‖z i-z j‖ := by
    rw [hpart, prod_union]
    exact disjoint_left.mpr fun j h₁ h₂ => (lt_asymm (mem_Iio.mp h₁)) (mem_Ioi.mp h₂)
  have flip : (∏ i, ∏ j ∈ Iio i, ‖z i-z j‖) = ∏ j, ∏ i ∈ Ioi j, ‖z i-z j‖ :=
    prod_comm' fun _ _ => by simp
  simp_rw [hrow]
  rw [prod_mul_distrib, flip, det_vandermonde, norm_prod, sq]
  simp_rw [norm_prod]
  congr 1
  apply prod_congr rfl
  intro i _
  exact prod_congr rfl (fun j _ => norm_sub_rev ..)

theorem absolute_discriminant {d : ℕ} (hd : 0 < d) (z : Fin d → ℂ) :
    ‖(rootPoly z).discr‖ = ‖(vandermonde z).det‖^2 := by
  have hpos : 0 < (rootPoly z).degree := natDegree_pos_iff_degree_pos.mp (by rwa [degree_eq])
  have h := resultant_deriv hpos
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le _) (IsAlgClosed.splits _),
    (monic z).leadingCoeff, one_pow, one_mul, mul_one, roots_eq z] at h
  rw [Multiset.map_map] at h
  change (∏ i, (rootPoly z).derivative.eval (z i)) = _ at h
  have ha := congrArg norm h.symm
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod, derivative_at,
    ← off_diagonal z] using ha

end Green93RootDifferenceDiscriminant
