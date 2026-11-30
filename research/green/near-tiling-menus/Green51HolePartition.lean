import Green51TranslatePartitionBound

/-! # Weights on uncovered group elements -/

open scoped Pointwise

open Finset Real
namespace Green51NearTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

def hole_weight (y : ℝ) (j : ℕ) := if j=0 then y else 1

def holes (B A : Finset G) : ℕ := (univ\(B+A)).card

theorem hole_polynomial (z y : ℝ) (a : ℕ) :
    polynomial z a (hole_weight y)=(1+z)^a-1+y := by
  have base : (∑ j∈range (a+1),(a.choose j:ℝ)*z^j)=(1+z)^a := by
    rw [add_comm (1:ℝ) z,add_pow]
    apply sum_congr rfl
    intro j hj
    simp [mul_comm]
  unfold polynomial
  rw [←base,sum_range_succ',sum_range_succ']
  simp [hole_weight]

theorem weight_product (B A : Finset G) {y : ℝ} (yp : 0≤y) :
    (∏ x:G,(hole_weight y (representation B A x))^((A.card:ℝ)⁻¹))=y^((holes B A:ℝ)/A.card) := by
  have each (x:G) : (hole_weight y (representation B A x))^((A.card:ℝ)⁻¹)=
      if x∈univ\(B+A) then y^((A.card:ℝ)⁻¹) else 1 := by
    by_cases h : x∈B+A <;> simp [hole_weight,representation_zero,h]
  simp only [each,prod_ite_mem,prod_const,holes,univ_inter]
  rw [←rpow_natCast,←rpow_mul yp]
  congr 1
  ring

theorem hole_partition (A : Finset G) (ap : A.Nonempty) {b : ℕ}
    (order : Fintype.card G=b*A.card) {z y : ℝ} (zp : 0<z) (yp : 0≤y) :
    (∑ B∈(univ : Finset G).powerset,z^B.card*y^((holes B A:ℝ)/A.card))≤((1+z)^A.card-1+y)^b := by
  have pos (j : ℕ) : 0≤hole_weight y j := by unfold hole_weight;split <;> positivity
  simpa only [partition,weight_product _ _ yp,hole_polynomial] using partition_bound A ap order zp (hole_weight y) pos

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.hole_weight
#print axioms Green51NearTilingMenus.holes
#print axioms Green51NearTilingMenus.hole_polynomial
#print axioms Green51NearTilingMenus.weight_product
#print axioms Green51NearTilingMenus.hole_partition
