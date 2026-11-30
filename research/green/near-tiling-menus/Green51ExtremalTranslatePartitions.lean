import Green51ProductColumnSets

/-! # Product subgroups maximize every nonnegative representation transform -/

open scoped Pointwise

open Finset Real Green51ExactTilingMenus
namespace Green51NearTilingMenus
open scoped Classical Pointwise
variable (H K : Type*) [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] [AddGroup H] [AddGroup K]

theorem column_weight (B : Finset (H × K)) (z : ℝ) (f : ℕ → ℝ) (pos : ∀ j,0≤f j) :
    z^B.card*(∏ x:H × K,(f (representation B (product_tile H K) x))^(((product_tile H K).card:ℝ)⁻¹))=
    ∏ k:K,(z^(column H K B k).card*f (column H K B k).card) := by
  have size : (product_tile H K).card=Fintype.card H := by simp [product_tile]
  have hp : (0:ℝ)<Fintype.card H := by exact_mod_cast Fintype.card_pos
  rw [size,Fintype.prod_prod_type_right,prod_mul_distrib,prod_pow_eq_pow_sum,cardinal_sum]
  congr 1
  apply prod_congr rfl
  intro k hk
  simp only [column_representation,prod_const,card_univ]
  rw [←rpow_natCast,←rpow_mul (pos _),inv_mul_cancel₀ hp.ne',rpow_one]

theorem subset_polynomial (z : ℝ) (f : ℕ → ℝ) :
    (∑ S:Finset H,z^S.card*f S.card)=polynomial z (Fintype.card H) f := by
  classical
  have all : (univ : Finset H).powerset=univ := by ext;simp
  rw [←all,sum_powerset,polynomial,card_univ]
  apply sum_congr rfl
  intro j hj
  simpa only [nsmul_eq_mul,card_univ] using sum_powersetCard j (univ : Finset H) (fun r => z^r*f r)

theorem product_partition (z : ℝ) (f : ℕ → ℝ) (pos : ∀ j,0≤f j) :
    partition (product_tile H K) z f=(polynomial z (Fintype.card H) f)^(Fintype.card K) := by
  have all : (univ : Finset (H × K)).powerset=univ := by ext;simp
  unfold partition
  rw [all]
  calc
    _ = ∑ B:Finset (H × K),∏ k:K,(z^(column H K B k).card*f (column H K B k).card) := sum_congr rfl (fun B _ => column_weight H K B z f pos)
    _ = ∑ c:K → Finset H,∏ k:K,(z^(c k).card*f (c k).card) := (split_columns H K).sum_comp (fun c : K → Finset H => ∏ k:K,(z^(c k).card*f (c k).card))
    _ = ∏ _k:K,∑ S:Finset H,z^S.card*f S.card := (Fintype.prod_sum (fun (_ : K) (S : Finset H) => z^S.card*f S.card)).symm
    _ = _ := by simp only [subset_polynomial H z f,prod_const,card_univ]

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.column_weight
#print axioms Green51NearTilingMenus.subset_polynomial
#print axioms Green51NearTilingMenus.product_partition
