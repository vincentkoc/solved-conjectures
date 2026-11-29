import Green51WeightTransform

/-! # Recovering the multiplicities of binary generator columns from labelled word weights -/
open Finset Green50Downsets Green50Sharp Green51Hadamard
open scoped Classical
namespace Green51ColumnWeights
local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [Fintype U] {n : ℕ}
def column (T : U →ₗ[F] Cube n) (i : Fin n) : U →ₗ[F] F := (LinearMap.proj i).comp T

private theorem weight_sum (z : Cube n) : (∑ i,sign (z i))=(n:ℤ)-2*(supp z).card := by
  have term (i : Fin n) : sign (z i) = 1 - (if z i ≠ 0 then (2:ℤ) else 0) := by
    by_cases h : z i=0 <;> simp [sign,h]
  simp_rw [term]
  simp [sum_sub_distrib,sum_ite,supp,mul_comm]

theorem inversion (T : U →ₗ[F] Cube n) (L : U →ₗ[F] F) :
    (∑ x:U,sign (L x)*((n:ℤ)-2*(supp (T x)).card)) =
      (Fintype.card U:ℤ)*(univ.filter (fun i => column T i=L)).card := by
  classical
  have eq (i : Fin n) : L+column T i=0 ↔ column T i=L := by
    constructor
    · intro h
      exact (add_right_cancel (h.trans (ZModModule.add_self (column T i)).symm)).symm
    · intro h
      rw [h,ZModModule.add_self]
  have cross (i : Fin n) : (∑ x:U,sign (L x)*sign (T x i))=
      if column T i=L then (Fintype.card U:ℤ) else 0 := by
    have h := character_sum (L+column T i)
    by_cases same : column T i=L
    · rw [if_pos ((eq i).mpr same)] at h
      rw [if_pos same]
      simpa only [LinearMap.add_apply,sign_add,column,LinearMap.comp_apply,LinearMap.proj_apply] using h
    · rw [if_neg (fun v => same ((eq i).mp v))] at h
      rw [if_neg same]
      simpa only [LinearMap.add_apply,sign_add,column,LinearMap.comp_apply,LinearMap.proj_apply] using h
  simp_rw [←weight_sum,mul_sum]
  rw [sum_comm]
  simp_rw [cross]
  simp [sum_ite,mul_comm]

theorem equal_columns {T S : U →ₗ[F] Cube n} (weights : ∀x,(supp (T x)).card=(supp (S x)).card)
    (L : U →ₗ[F] F) :
    (univ.filter (fun i => column T i=L)).card = (univ.filter (fun i => column S i=L)).card := by
  classical
  have h := inversion T L
  simp_rw [weights] at h
  have eq := h.symm.trans (inversion S L)
  have nz : (Fintype.card U:ℤ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  exact_mod_cast mul_left_cancel₀ nz eq

end Green51ColumnWeights
#print axioms Green51ColumnWeights.equal_columns
