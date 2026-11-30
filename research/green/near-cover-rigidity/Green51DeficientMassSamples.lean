import Green51SelectedMassTransform

/-! # Counting samples with too few sites in a class of multiplicities -/

open scoped Pointwise

open Finset Real Green51EmptyBinFrontier Green51NearTilingMenus
namespace Green51NearCoverRigidity
open scoped Pointwise Classical
variable {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]

def sites (S : Finset ℕ) (B A : Finset G) : ℕ :=
  (univ.filter fun x => representation B A x∈S).card

noncomputable def flagged (A : Finset G) (b : ℕ) (δ : ℝ) (S : Finset ℕ) (v : ℝ) :=
  (near_samples A b δ).filter fun B => (sites S B A:ℝ)≤v*b*A.card

noncomputable def families (menu : Finset (Finset G)) (b : ℕ) (δ : ℝ) (S : Finset ℕ) (v : ℝ) :=
  menu.biUnion fun A => flagged A b δ S v

noncomputable def bad_fraction (menu : Finset (Finset G)) (b : ℕ) (δ : ℝ) (S : Finset ℕ) (v : ℝ) :=
  ((families menu b δ S v).card:ℝ)/((Fintype.card G).choose b:ℝ)

theorem mem_flagged {A B : Finset G} {b : ℕ} {δ v : ℝ} {S : Finset ℕ} :
    B∈flagged A b δ S v ↔ (B.card=b ∧ (holes B A:ℝ)≤δ*b*A.card) ∧ (sites S B A:ℝ)≤v*b*A.card := by
  simp only [flagged,mem_filter,mem_near_sample]

theorem mask_product (S : Finset ℕ) (s : ℝ) (B A : Finset G) :
    (∏ x:G,(mask S s (representation B A x))^((A.card:ℝ)⁻¹))=exp (-s*((sites S B A:ℝ)/A.card)) := by
  let U := univ.filter (fun x => representation B A x∈S)
  have each (x : G) : (mask S s (representation B A x))^((A.card:ℝ)⁻¹)=
      if x∈U then exp (-s*(A.card:ℝ)⁻¹) else 1 := by
    by_cases hx : representation B A x∈S <;> simp [mask,U,hx,←exp_mul]
  simp only [each,prod_ite_mem,prod_const,univ_inter,←exp_nat_mul]
  change exp ((sites S B A:ℝ)*_)=_
  congr 1;ring

theorem double_product {t : ℝ} (tp : 0<t) (S : Finset ℕ) (s : ℝ) (B A : Finset G) :
    (∏ x:G,(doubly_tilted t S s (representation B A x))^((A.card:ℝ)⁻¹))=
      (penalty t)^((holes B A:ℝ)/A.card)*exp (-s*((sites S B A:ℝ)/A.card)) := by
  have yp : 0<penalty t := by rw [penalty_eq tp];positivity [share_pos tp]
  have nh (j : ℕ) : 0≤hole_weight (penalty t) j := by unfold hole_weight;split <;> positivity
  simp only [doubly_tilted,mul_rpow (nh _) (mask_positive _ _ _).le,prod_mul_distrib,weight_product _ _ yp.le,mask_product]

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.sites
#print axioms Green51NearCoverRigidity.flagged
#print axioms Green51NearCoverRigidity.families
#print axioms Green51NearCoverRigidity.bad_fraction
#print axioms Green51NearCoverRigidity.mem_flagged
#print axioms Green51NearCoverRigidity.mask_product
#print axioms Green51NearCoverRigidity.double_product
