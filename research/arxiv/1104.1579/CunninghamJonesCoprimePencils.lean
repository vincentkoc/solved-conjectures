import CunninghamJonesPencilGroup

/-! Distinct slopes give coprime pencils before each power substitution. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
noncomputable section
variable {K : Type*} [Field K]

theorem distinct_pencils_coprime (p : K[X]) (b : K) {s t : K} (ne : s≠t) :
    IsCoprime (pencil p b s) (pencil p b t) := by
  let u := RatFunc.C (t-s)*RatFunc.X
  have unit : u≠0 := mul_ne_zero ((_root_.map_ne_zero RatFunc.C).mpr (sub_ne_zero.mpr ne.symm)) RatFunc.X_ne_zero
  have diff : pencil p b s-pencil p b t=C u := by
    simp only [pencil,u,map_sub,map_add,map_mul]
    ring
  refine ⟨C u⁻¹,-C u⁻¹,?_⟩
  rw [neg_mul,←sub_eq_add_neg,←mul_sub,diff,←C_mul,inv_mul_cancel₀ unit,C_1]

theorem pencil_slope_injective [CharZero K] {s : K} (ns : s≠0) :
    Function.Injective (fun j : ℕ => (4:K)^j*s) := by
  intro i j eq
  have pow : (4:K)^i=(4:K)^j := mul_right_cancel₀ ns eq
  exact (pow_right_injective₀ (by decide : 0<(4:ℕ)) (by decide)) (by exact_mod_cast pow)

theorem pencil_product_shape [CharZero K] {n : ℕ} (hn : 1<n) {b s : K} (ns : s≠0) (A : Finset ℕ) :
    let f := ∏ k∈A,pencil (geom K n) b ((4:K)^k*s)
    f.Monic ∧ f.Separable ∧ f.natDegree=A.card*n := by
  let f (i : ℕ) := pencil (geom K n) b ((4:K)^i*s)
  have shapes (i : ℕ) : (f i).Monic ∧ (f i).Separable ∧ (f i).natDegree=n :=
    geom_pencil_shape hn (mul_ne_zero (pow_ne_zero _ (by norm_num)) ns)
  refine ⟨monic_prod_of_monic _ _ (fun i _ => (shapes i).1),?_,?_⟩
  · apply separable_prod' _ (fun i _ => (shapes i).2.1)
    intro i _ j _ ij
    exact distinct_pencils_coprime _ _ (fun eq => ij (pencil_slope_injective ns eq))
  · change (∏ i∈A,f i).natDegree=_
    rw [natDegree_prod_of_monic _ _ (fun i _ => (shapes i).1)]
    simp [(shapes _).2.2]

#print axioms distinct_pencils_coprime
#print axioms pencil_product_shape
end
end CunninghamChain.JonesJointFields
