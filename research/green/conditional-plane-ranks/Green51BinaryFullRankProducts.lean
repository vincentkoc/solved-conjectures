import Green51BinaryTupleCoordinates
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # The Euler product for independent affine samples -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51OmissionHyperplaneWindow Filter
open scoped Classical Topology

noncomputable def iidFull (d a : ℕ) : ℝ :=
  (Nat.card {v : Fin (a+1) → Cube d // ¬enclosed (points v)} : ℝ) / ((2:ℝ)^d)^(a+1)

noncomputable def finiteProduct (b d : ℕ) : ℝ :=
  ∏ j∈range d, (1-(1/2:ℝ)^(b+1+j))

noncomputable def rankLimit (b : ℕ) : ℝ := ∏' j : ℕ, (1-(1/2:ℝ)^(b+1+j))

theorem full_ratio {d a : ℕ} (room : d≤a) :
    iidFull d a = ∏ i : Fin d, (((2:ℝ)^a-(2:ℝ)^(i:ℕ))/(2:ℝ)^a) := by
  unfold iidFull
  rw [full_count room,Nat.cast_mul,Nat.cast_prod,prod_div_distrib]
  have reduce (i : Fin d) : ((2^a-2^(i:ℕ):ℕ):ℝ)=(2:ℝ)^a-2^(i:ℕ) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) (i.isLt.le.trans room))]
    push_cast
    rfl
  simp only [reduce,Nat.cast_pow,Nat.cast_ofNat,prod_const,card_univ,Fintype.card_fin]
  rw [pow_succ,← pow_mul,← pow_mul, Nat.mul_comm d a]
  field_simp

theorem full_product (b d : ℕ) : iidFull d (d+b)=finiteProduct b d := by
  rw [full_ratio (by omega),Fin.prod_univ_eq_prod_range (fun i : ℕ => ((2:ℝ)^(d+b)-2^i)/2^(d+b)) d,finiteProduct,
    ← prod_range_reflect (fun j => 1-(1/2:ℝ)^(b+1+j)) d]
  apply prod_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  have sum : i+(b+1+(d-1-i))=d+b := by omega
  have powers : (2:ℝ)^(d+b)=(2:ℝ)^i * 2^(b+1+(d-1-i)) := by rw [← pow_add,sum]
  rw [powers,one_div_pow]
  field_simp

private theorem log_sum (b : ℕ) :
    Summable (fun j : ℕ => Real.log (1-(1/2:ℝ)^(b+1+j))) := by
  have geom := summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)
  have s := (geom.mul_left ((1/2:ℝ)^(b+1))).neg
  simpa only [pow_add,sub_eq_add_neg] using Real.summable_log_one_add_of_summable s

private theorem factors_pos (b j : ℕ) : 0<1-(1/2:ℝ)^(b+1+j) := by
  have := pow_lt_one₀ (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
    (by omega : b+1+j≠0)
  linarith

theorem product_limit (b : ℕ) : Tendsto (finiteProduct b) atTop (𝓝 (rankLimit b)) := by
  exact (Real.multipliable_of_summable_log (fun j => factors_pos b j) (log_sum b)).tendsto_prod_tprod_nat

theorem product_pos (b : ℕ) : 0<rankLimit b := by
  unfold rankLimit
  rw [← Real.rexp_tsum_eq_tprod (fun j => factors_pos b j) (log_sum b)]
  exact Real.exp_pos _

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.full_ratio
#print axioms Green51ConditionalPlaneRanks.full_product
#print axioms Green51ConditionalPlaneRanks.product_limit
#print axioms Green51ConditionalPlaneRanks.product_pos
