import Green51CentralBinomialWeight

/-! # An explicit entropy bound uniform in the ambient group size -/

open scoped Pointwise

open Finset Real Green51NearTilingMenus
namespace Green51OccupancyTypes
open scoped Classical Pointwise

theorem sample_mode {a b : ℕ} (ha : 1<a) (bp : 0<b) :
    central_mass b (b*(a-1))=binomial_atom (b*a) b (1/(a:ℝ)) (1-1/(a:ℝ)) := by
  have ac : (0:ℝ)<a := by exact_mod_cast (show 0<a by omega)
  have bc : (0:ℝ)<b := by exact_mod_cast bp
  have sum : b+b*(a-1)=b*a := by
    rw [Nat.add_comm,←Nat.mul_succ]
    exact congrArg (b * ·) (show (a-1).succ=a by omega)
  unfold central_mass
  rw [sum,Nat.cast_mul,Nat.cast_sub (by omega : 1≤a),Nat.cast_one]
  rw [show (b:ℝ)+b*((a:ℝ)-1)=b*a by ring]
  congr 1 <;> field_simp [ac.ne',bc.ne'] <;> ring

theorem central_cost {a b : ℕ} (ha : 1<a) (bp : 0<b) :
    sqrt π≤binomial_atom (b*a) b (1/(a:ℝ)) (1-1/(a:ℝ))*(Stirling.stirlingSeq 1)^2*sqrt (2*b) := by
  rw [←sample_mode ha bp]
  exact central_lower bp (Nat.mul_pos bp (by omega))

theorem uniform_entropy {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G]
    (A : Finset G) (ha : 1<A.card) {b : ℕ} (bp : 0<b) (order : Fintype.card G=b*A.card)
    (μ : ℕ → ℝ) (nn : ∀ j,0≤μ j) (total : ∑ j∈range (A.card+1),μ j=1) :
    sqrt π*type_fraction A b μ≤(Stirling.stirlingSeq 1)^2*sqrt (2*b)*
      exp (-(b:ℝ)*divergence A.card (1/(A.card:ℝ)) (1-1/(A.card:ℝ)) μ) := by
  have ar : (1:ℝ)<A.card := by exact_mod_cast ha
  have pp : 0<1/(A.card:ℝ) := by positivity
  have qp : 0<1-1/(A.card:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr ar)
  have norm : 1/(A.card:ℝ)+(1-1/(A.card:ℝ))=1 := by ring
  have h := entropy_bound A (card_pos.mp (by omega)) order pp qp norm μ nn total
  rw [order] at h
  have cost := central_cost ha bp
  have frac : 0≤type_fraction A b μ := by unfold type_fraction;positivity
  have scaled := mul_le_mul_of_nonneg_right h (show 0≤(Stirling.stirlingSeq 1)^2*sqrt (2*b) by positivity)
  have first := mul_le_mul_of_nonneg_right cost frac
  nlinarith only [first,scaled]

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.sample_mode
#print axioms Green51OccupancyTypes.central_cost
#print axioms Green51OccupancyTypes.uniform_entropy
