import Green51SliceWeightProducts
import Green51SliceRepresentationMasks

/-! # Coefficients of the fixed-size joint representation inventory -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers
namespace Green51UniformSliceSpectrum
open scoped Classical Pointwise

abbrev Counts := ℕ×ℕ×ℕ
abbrev Inventory := AddMonoidAlgebra ℕ Counts

noncomputable def exponent_monomial (j : Counts) : Inventory := AddMonoidAlgebra.single j 1

noncomputable def slice_polynomial (N : ℕ) : Inventory :=
  (inventory (exponent_monomial (1,0,0)) (exponent_monomial (0,1,0))
    (exponent_monomial (0,0,1)))^(N/4)

noncomputable def slice_count {n : ℕ} (a b : Cube n) (s r t : ℕ) : ℕ :=
  (univ.filter (fun A : Finset (Cube n) =>
    A.card=s ∧ (representatives A a).card=r ∧ (representatives A b).card=t)).card

theorem variable_product (s r t : ℕ) :
    exponent_monomial (1,0,0)^s * exponent_monomial (0,1,0)^r * exponent_monomial (0,0,1)^t =
      exponent_monomial (s,r,t) := by
  simp [exponent_monomial,Prod.smul_mk,Prod.mk_add_mk]

theorem joint_count {n : ℕ} {a b : Cube n} (ha : a≠0) (hb : b≠0) (ne : a≠b) (s r t : ℕ) :
    slice_count a b s r t=(slice_polynomial (Fintype.card (Cube n))).coeff (s,r,t) := by
  classical
  let Z := exponent_monomial (1,0,0)
  let U := exponent_monomial (0,1,0)
  let V := exponent_monomial (0,0,1)
  have form := (subset_weight_identity a b Z U V).trans (mask_generating_function ha hb ne Z U V)
  change _=(inventory Z U V ^ (Fintype.card (Cube n)/4)).coeff (s,r,t)
  rw [←form]
  simp only [Z,U,V,variable_product]
  simp only [exponent_monomial,AddMonoidAlgebra.coeff_sum,
    Finsupp.finset_sum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  rw [slice_count,Finset.card_filter]
  apply sum_congr rfl
  intro A _
  simp [Prod.ext_iff]

end Green51UniformSliceSpectrum

#print axioms Green51UniformSliceSpectrum.exponent_monomial
#print axioms Green51UniformSliceSpectrum.slice_polynomial
#print axioms Green51UniformSliceSpectrum.slice_count
#print axioms Green51UniformSliceSpectrum.variable_product
#print axioms Green51UniformSliceSpectrum.joint_count
