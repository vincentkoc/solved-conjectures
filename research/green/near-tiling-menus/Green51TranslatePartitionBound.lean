import Green51RegularTranslateWeights

/-! # An extremal partition function for regular translates -/

open scoped Pointwise

open Finset Real Green39WeightedSubsetAverage
namespace Green51NearTilingMenus
open scoped Classical Pointwise

noncomputable def polynomial (z : ℝ) (a : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j∈range (a+1),(a.choose j:ℝ)*(z^j*f j)

noncomputable def partition {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (z : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ B∈(univ : Finset G).powerset,z^B.card*(∏ x:G,(f (representation B A x))^((A.card:ℝ)⁻¹))

theorem normalization (z : ℝ) {k n : ℕ} (le : k≤n) :
    (z/(1+z))^k*(1/(1+z))^(n-k)=z^k/(1+z)^n := by
  rw [div_pow,div_pow,div_mul_div_comm,one_pow,mul_one,←pow_add]
  congr 2
  omega

theorem normalize_partition {G : Type*} [Fintype G] (z : ℝ) (F : Finset G → ℝ) :
    avg (z/(1+z)) (1/(1+z)) univ F=(∑ B∈(univ : Finset G).powerset,z^B.card*F B)/(1+z)^(Fintype.card G) := by
  rw [Finset.sum_div]
  unfold avg
  apply sum_congr rfl
  intro B hb
  rw [normalization z (card_le_card (mem_powerset.mp hb)),card_univ]
  ring

theorem normalize_polynomial (z : ℝ) (a : ℕ) (f : ℕ → ℝ) :
    binomial_transform (z/(1+z)) (1/(1+z)) a f=polynomial z a f/(1+z)^a := by
  unfold binomial_transform polynomial
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  rw [normalization z (by have := mem_range.mp hj;omega : j≤a)]
  ring

theorem partition_bound {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G] (A : Finset G) (ap : A.Nonempty) {b : ℕ}
    (order : Fintype.card G=b*A.card) {z : ℝ} (zp : 0<z) (f : ℕ → ℝ) (pos : ∀ j,0≤f j) :
    partition A z f ≤ (polynomial z A.card f)^b := by
  have sp : 0<1+z := by linarith
  have norm : z/(1+z)+1/(1+z)=1 := by field_simp;ring
  have h := weighted_transform A ap order (div_pos zp sp) (one_div_pos.mpr sp) norm f pos
  rw [normalize_partition,normalize_polynomial,div_pow,←pow_mul,Nat.mul_comm A.card b,←order] at h
  exact (div_le_div_iff_of_pos_right (pow_pos sp _)).mp h

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.polynomial
#print axioms Green51NearTilingMenus.partition
#print axioms Green51NearTilingMenus.normalization
#print axioms Green51NearTilingMenus.normalize_partition
#print axioms Green51NearTilingMenus.normalize_polynomial
#print axioms Green51NearTilingMenus.partition_bound
