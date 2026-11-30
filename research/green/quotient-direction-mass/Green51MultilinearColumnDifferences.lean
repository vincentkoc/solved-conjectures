import Green51BooleanEvaluationColumns

/-! # A directional difference lowers the degree of a Boolean evaluation column -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51PolynomialWitnesses
open scoped BigOperators Classical
namespace Green51QuotientDirections

theorem product_value {n k : ℕ} (x : 𝔽₂ n) (U : Sites n k) :
    column k x U = ∏ j ∈ U.val,x j := by
  classical
  by_cases yes : ∀ j ∈ U.val,x j = 1
  · rw [column,if_pos yes,prod_eq_one yes]
  · obtain ⟨i,bad⟩ := not_forall.mp yes
    push_neg at bad
    obtain ⟨iu',ne⟩ := bad
    have zero := ((show ∀ a : F,a = 0 ∨ a = 1 by decide) (x i)).resolve_right ne
    rw [column,if_neg yes,prod_eq_zero iu' zero]

noncomputable def readSmall {n : ℕ} (k : ℕ) (P : Finset (Fin n)) : Columns n k →ₗ[F] F :=
  if h : P.card ≤ k then LinearMap.proj ⟨P,h⟩ else 0

noncomputable def derivative {n : ℕ} (k : ℕ) (w : 𝔽₂ n) : Columns n k →ₗ[F] Columns n (k + 1) :=
  LinearMap.pi (fun U => ∑ P ∈ U.val.powerset.erase U.val,
    (∏ j ∈ U.val \ P,w j) • readSmall k P)

theorem degree_step {n : ℕ} (k : ℕ) (x w : 𝔽₂ n) :
    column (k + 1) (x + w) = column (k + 1) x + derivative k w (column k x) := by
  classical
  ext U
  change column (k + 1) (x + w) U = column (k + 1) x U + _
  rw [product_value,product_value]
  change (∏ i ∈ U.val,(x i + w i)) = _
  rw [prod_add]
  let term (P : Finset (Fin n)) := (∏ i ∈ P,x i) * ∏ j ∈ U.val \ P,w j
  have split := sum_erase_add U.val.powerset term (mem_powerset.mpr (Subset.rfl : U.val ⊆ U.val))
  have common : term U.val = ∏ i ∈ U.val,x i := by simp [term]
  change (∑ P ∈ U.val.powerset,term P) = _
  rw [←split,common,add_comm]
  congr 1
  simp only [derivative,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro P hp
  obtain ⟨ne,sub⟩ := mem_erase.mp hp
  have small : P.card ≤ k := by
    have less := card_lt_card ((ssubset_iff_subset_ne).mpr ⟨mem_powerset.mp sub,ne⟩)
    have bound := U.property
    omega
  simp [term,readSmall,small,product_value,mul_comm]

end Green51QuotientDirections

#print axioms Green51QuotientDirections.product_value
#print axioms Green51QuotientDirections.degree_step
